import Proofs.BlsFp12CyclotomicPow.RISCVCopy
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsFp12CyclotomicPow.ARMZeroSeedMemory

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
open Crypto.HMACSHA256.ARM64 (writeWords)

def loop (body : List Op) (n : Nat) (s : CPU) : CPU :=
  Nat.rec s (fun _ out => execute body out) n

theorem loop_succ (body : List Op) (n : Nat) (s : CPU) : loop body (n + 1) s = execute body (loop body n s) := rfl

structure Copied (initial out : CPU) (n : Nat) : Prop where
  memory : out.mem = copyWords initial.mem (initial.reg 30) (initial.reg 29) n
  source : out.reg 29 = initial.reg 29 + BitVec.ofNat 64 (8 * n)
  target : out.reg 30 = initial.reg 30 + BitVec.ofNat 64 (8 * n)
  counter : out.reg 7 = initial.reg 7 - BitVec.ofNat 64 n

theorem copy_prefix (s : CPU) (total : Nat) (fits : total ≤ 72)
    (dst : (copiedRegion (s.reg 30) total).Valid) (src : (copiedRegion (s.reg 29) total).Valid)
    (apart : (copiedRegion (s.reg 30) total).Disjoint (copiedRegion (s.reg 29) total))
    (count : s.reg 7 = BitVec.ofNat 64 total) (n : Nat) (bound : n ≤ total) :
    Copied s (loop copyCycle n s) n ∧
      (loop copyCycle n s).pc = (if n = total ∧ 0 < n then s.pc + 18#64 else s.pc) := by
  induction n with
  | zero => exact ⟨⟨rfl, by simp [loop], by simp [loop], by simp [loop]⟩, by simp [loop]⟩
  | succ n ih =>
    let mid := loop copyCycle n s
    obtain ⟨early, pc⟩ := ih (by omega)
    have old : mid.pc = s.pc := by
      simpa [show ¬(n = total ∧ 0 < n) by omega] using pc
    have mem := early.memory
    have regs := early.counter
    have dec : mid.reg 7 = 1#64 ↔ n + 1 = total := by
      rw [regs, count]
      have tf : total < 2^64 := by omega
      have nf : n < 2^64 := by omega
      rw [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt tf, Nat.mod_eq_of_lt nf]
      change (2^64 - n + total) % 2^64 = 1 ↔ _
      have effect : 2^64 - n + total = (total - n) + 2^64 := by omega
      rw [effect, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have next := copy_cycle mid
    obtain ⟨lastMem, lastSource, lastTarget, lastReg, lastPC⟩ := next
    rw [loop_succ]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [lastMem, early.target, early.source, mem]
      rw [source_word _ _ _ _ _ _ dst src (.inr apart) (Nat.le_refl _) (by omega)]
      rfl
    · rw [lastSource, early.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [lastTarget, early.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [lastReg, regs, BitVec.sub_sub, BitVec.ofNat_add]
    · rw [lastPC, old]
      by_cases eq : n + 1 = total
      · rw [if_pos (dec.mpr eq), if_pos ⟨eq, by omega⟩]
      · have notLast : mid.reg 7 ≠ 1#64 := fun h => eq (dec.mp h)
        rw [if_neg notLast, if_neg (fun h => eq h.1)]

structure Zeroed (initial out : CPU) (n : Nat) : Prop where
  memory : out.mem = writeWords initial.mem (initial.reg 30) (fun _ => 0#64) n
  target : out.reg 30 = initial.reg 30 + BitVec.ofNat 64 (8 * n)
  counter : out.reg 7 = initial.reg 7 - BitVec.ofNat 64 n

theorem zero_prefix (s : CPU) (total : Nat) (fits : total ≤ 72)
    (count : s.reg 7 = BitVec.ofNat 64 total) (n : Nat) (bound : n ≤ total) :
    Zeroed s (loop zeroCycle n s) n ∧
      (loop zeroCycle n s).pc = (if n = total ∧ 0 < n then s.pc + 12#64 else s.pc) := by
  induction n with
  | zero => exact ⟨⟨rfl, by simp [loop], by simp [loop]⟩, by simp [loop]⟩
  | succ n ih =>
    let mid := loop zeroCycle n s
    obtain ⟨early, pc⟩ := ih (by omega)
    have old : mid.pc = s.pc := by
      simpa [show ¬(n = total ∧ 0 < n) by omega] using pc
    have regs := early.counter
    have dec : mid.reg 7 = 1#64 ↔ n + 1 = total := by
      rw [regs, count]
      have tf : total < 2^64 := by omega
      have nf : n < 2^64 := by omega
      rw [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt tf, Nat.mod_eq_of_lt nf]
      change (2^64 - n + total) % 2^64 = 1 ↔ _
      have effect : 2^64 - n + total = (total - n) + 2^64 := by omega
      rw [effect, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨lastMem, lastTarget, lastReg, lastPC⟩ := zero_cycle mid
    rw [loop_succ]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [lastMem, early.target, early.memory]
      rfl
    · rw [lastTarget, early.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [lastReg, regs, BitVec.sub_sub, BitVec.ofNat_add]
    · rw [lastPC, old]
      by_cases eq : n + 1 = total
      · rw [if_pos (dec.mpr eq), if_pos ⟨eq, by omega⟩]
      · have notLast : mid.reg 7 ≠ 1#64 := fun h => eq (dec.mp h)
        rw [if_neg notLast, if_neg (fun h => eq h.1)]

end Crypto.BlsFp12CyclotomicPow.RISCV64
