import Proofs.BlsG2Add.RISCVFillSteps
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents read_slice write_slice)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem count_last {n total : Nat} (bound : total < 2^64) (fits : n < total) :
    BitVec.ofNat 64 total - BitVec.ofNat 64 n = 1#64 ↔ n+1 = total := by
  rw [← BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  change (2^64 - n + total) % 2^64 = 1 ↔ _
  have eq : 2^64 - n + total = (total-n)+2^64 := by omega
  rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  omega

structure ZeroFilled (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = writeWords s.mem (s.reg 30#5) (fun _ => 0) n
  pointer : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8 * n)
  count : t.reg 7#5 = s.reg 7#5 - BitVec.ofNat 64 n
  base : t.reg 24#5 = s.reg 24#5
  pc : t.pc = if n = 36 then s.pc+12#64 else s.pc

theorem zero_loop (s : CPU) (count : s.reg 7#5 = 36#64) (n : Nat) (fits : n ≤ 36) :
    ZeroFilled s (loop zeroCycle n s) n := by
  induction n with
  | zero => exact ⟨rfl,by simp [loop],by simp [loop],rfl,rfl⟩
  | succ n ih =>
    let prior := loop zeroCycle n s
    have old := ih (by omega)
    obtain ⟨mem,ptr,remaining,base,loc⟩ := zero_step prior
    have here : prior.pc = s.pc := by simpa only [if_neg (by omega : n ≠ 36)] using old.pc
    have last : prior.reg 7#5 = 1#64 ↔ n+1 = 36 := by
      rw [old.count,count]
      exact count_last (by decide) (by omega)
    change ZeroFilled s (execute zeroCycle prior) (n+1)
    refine ⟨?_,?_,?_,base.trans old.base,?_⟩
    · rw [mem,old.memory,old.pointer]
      rfl
    · rw [ptr,old.pointer,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [remaining,old.count,BitVec.sub_sub,BitVec.ofNat_add]
    · rw [loc,here]
      by_cases final : n+1 = 36
      · rw [if_pos (last.mpr final),if_pos final]
      · rw [if_neg (fun h => final (last.mp h)),if_neg final]

def pairStores (m : Crypto.RISCV64.Memory) (target : Addr) (words : Nat → Addr) : Nat → Crypto.RISCV64.Memory
  | 0 => m
  | n+1 =>
    let previous := pairStores m target words n
    let p := target+BitVec.ofNat 64 (8 * n)
    (previous.write64 p (words n)).write64 (p+96#64) (words n)

def constantsWords (s : CPU) (i : Nat) : Addr := wordAt s.mem (s.reg 14#5) i

structure CopiedTwice (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = pairStores s.mem (s.reg 15#5) (constantsWords s) n
  inPtr : t.reg 14#5 = s.reg 14#5 + BitVec.ofNat 64 (8 * n)
  outPtr : t.reg 15#5 = s.reg 15#5 + BitVec.ofNat 64 (8 * n)
  count : t.reg 12#5 = s.reg 12#5 - BitVec.ofNat 64 n
  pc : t.pc = if n = 6 then s.pc+14#64 else s.pc

theorem copy_loop (s : CPU) (count : s.reg 12#5 = 6#64)
    (unchanged : ∀ i < 6, (pairStores s.mem (s.reg 15#5) (constantsWords s) i).read64
      (s.reg 14#5+BitVec.ofNat 64 (8 * i)) = constantsWords s i)
    (n : Nat) (fits : n ≤ 6) :
    CopiedTwice s (loop oneCycle n s) n := by
  induction n with
  | zero => exact ⟨rfl,by simp [loop],by simp [loop],by simp [loop],rfl⟩
  | succ n ih =>
    let prior := loop oneCycle n s
    have old := ih (by omega)
    obtain ⟨mem,read,write,remaining,loc⟩ := copy_step prior
    have here : prior.pc = s.pc := by simpa only [if_neg (by omega : n ≠ 6)] using old.pc
    have last : prior.reg 12#5 = 1#64 ↔ n+1 = 6 := by
      rw [old.count,count]
      exact count_last (by decide) (by omega)
    change CopiedTwice s (execute oneCycle prior) (n+1)
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [mem,twinWrite,old.memory,old.inPtr,old.outPtr,unchanged n (by omega)]
      rfl
    · rw [read,old.inPtr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [write,old.outPtr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [remaining,old.count,BitVec.sub_sub,BitVec.ofNat_add]
    · rw [loc,here]
      by_cases final : n+1 = 6
      · rw [if_pos (last.mpr final),if_pos final]
      · rw [if_neg (fun h => final (last.mp h)),if_neg final]

end Crypto.BlsG2Add.RISCV64
