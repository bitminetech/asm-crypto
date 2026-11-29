import Proofs.Keccak256.X86RoundBody
import Proofs.HMACSHA256.X86Zero

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.X86_64 (storeSteps storeWord storeWord_empty storeWord_step)
open Crypto.HMACSHA256.ARM64 (writeWords)

structure Zeroed (before after : Cpu) (total index : Nat) : Prop where
  rip : after.rip = before.rip
  live : after.ms = none
  flags : after.flags = before.flags
  dest : after.regs.get .rdi = wordAddress (before.regs.get .rdi) index
  count : after.regs.get .rcx = BitVec.ofNat 64 (total - index)
  regs : ∀ r, r ≠ .rdi → r ≠ .rcx → after.regs.get r = before.regs.get r
  memory : byteView after.mem = writeWords (byteView before.mem) (before.regs.get .rdi)
    (fun _ => 0#64) index

theorem zero_prefix (cpu : Cpu) (total n : Nat) (bound : n ≤ total) (fits : total < 2^64)
    (live : cpu.ms = none) (df : cpu.flags.df = false)
    (count : cpu.regs.get .rcx = BitVec.ofNat 64 total) (zero : cpu.regs.get .rax = 0#64) :
    Zeroed cpu (storeSteps cpu n) total n := by
  induction n with
  | zero =>
    exact ⟨rfl, live, rfl, by simp [storeSteps, wordAddress],
      by simpa using count, fun _ _ _ => rfl, rfl⟩
  | succ n ih =>
    let current := storeSteps cpu n
    have old : Zeroed cpu current total n := ih (by omega)
    have enough : current.regs.get .rcx ≠ 0#64 := by
      rw [old.count]
      intro eq
      have same := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total - n < 2^64)] at same
      change total - n = 0 at same
      omega
    change Zeroed cpu (X86.step storeWord current) total (n + 1)
    rw [storeWord_step current old.live (by rw [old.flags]; exact df) enough]
    refine ⟨old.rip, old.live, old.flags, ?_, ?_, ?_, ?_⟩
    · simp (config := { decide := true }) [old.dest, wordAddress, Nat.mul_succ, BitVec.ofNat_add,
        BitVec.add_assoc, Regs.get_set_ne]
    · simp only [Regs.get_set_same, old.count]
      have balance : total - n = (total - (n + 1)) + 1 := by omega
      nth_rw 1 [balance]
      simp only [BitVec.ofNat_add, BitVec.add_sub_cancel]
    · intro reg notDI notCX
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm notCX), Regs.get_set_ne _ _ _ _ (Ne.symm notDI)]
      exact old.regs reg notDI notCX
    · change byteView (current.mem.writeSize .q (current.regs.get .rdi) (current.regs.get .rax)) = _
      rw [byteView_write64, old.dest, old.regs .rax (by decide) (by decide), zero, old.memory]
      rfl

theorem zero_done (cpu : Cpu) (total : Nat) (fits : total < 2^64)
    (live : cpu.ms = none) (df : cpu.flags.df = false)
    (count : cpu.regs.get .rcx = BitVec.ofNat 64 total) (zero : cpu.regs.get .rax = 0#64) :
    let out := storeSteps cpu (total + 1)
    out.rip = cpu.rip + 3#64 ∧ out.ms = none ∧ out.flags = cpu.flags ∧
    (∀ reg, reg ≠ .rdi → reg ≠ .rcx → out.regs.get reg = cpu.regs.get reg) ∧
    byteView out.mem = writeWords (byteView cpu.mem) (cpu.regs.get .rdi) (fun _ => 0#64) total := by
  have old := zero_prefix cpu total total (by omega) fits live df count zero
  have empty : (storeSteps cpu total).regs.get .rcx = 0#64 := by rw [old.count, Nat.sub_self]
  dsimp only [storeSteps]
  rw [storeWord_empty _ old.live empty]
  exact ⟨congrArg (· + 3#64) old.rip, old.live, old.flags, old.regs, old.memory⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
theorem zero_decoded : decodeAt 0x4a = some storeWord ∧ decodeAt 0x75 = some storeWord := by decide +kernel

end Crypto.Keccak256.X86_64
