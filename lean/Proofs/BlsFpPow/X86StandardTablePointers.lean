import Proofs.BlsFpPow.X86StandardSeedMemory
import Proofs.BlsFpPow.X86TableLatch

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect move move_effect)
open Crypto.BlsFpPow.X86_64 (tableAddressAt setCounter tableInit tableLatch)

def tableArgs : List Instr :=
  [leaWord .rdi .r13 (-48#64) 4, leaWord .rsi .rsp 96#64 5, move .rdx .r13]

set_option maxRecDepth 16000 in
theorem table_sites (accelerated : Bool) :
    checkedFragment accelerated 173 tableInit = true ∧
    checkedFragment accelerated 187 tableArgs = true ∧
    checkedFragment accelerated 204 tableLatch = true ∧
    checkedFragment accelerated 218 [setCounter 95#64] = true := by
  cases accelerated <;> decide +kernel

structure Prepared (s t : Cpu) (dest lhs rhs : Val) : Prop where
  output : t.regs.get .rdx = dest
  left : t.regs.get .rdi = lhs
  right : t.regs.get .rsi = rhs
  stack : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 12#64
  memory : t.mem = s.mem
  live : t.ms = s.ms

private theorem previous_address (sp : Val) (n : Nat) (positive : 0 < n) :
    tableAddressAt sp n - 48#64 = tableAddressAt sp (n - 1) := by
  have offset : 48 + 48 * (n - 1) + 48 = 48 + 48 * n := by omega
  unfold tableAddressAt
  rw [← offset, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

set_option maxRecDepth 12000 in
theorem prepare_table (s : Cpu) (n : Nat) (positive : 0 < n)
    (live : s.ms = none) (cursor : s.regs.get .r13 = tableAddressAt (s.regs.get .rsp) n) :
    Prepared s (execute tableArgs s) (tableAddressAt (s.regs.get .rsp) n)
      (tableAddressAt (s.regs.get .rsp) (n - 1)) (tableAddressAt (s.regs.get .rsp) 1) := by
  let left := step (leaWord .rdi .r13 (-48#64) 4) s
  let right := step (leaWord .rsi .rsp 96#64 5) left
  have p : left = _ := lea_word_effect s .rdi .r13 (-48#64) 4 live
  have nextLive : left.ms = none := (congrArg Cpu.ms p).trans live
  have q : right = _ := lea_word_effect left .rsi .rsp 96#64 5 nextLive
  have finalLive : right.ms = none := (congrArg Cpu.ms q).trans nextLive
  have r := move_effect right .rdx .r13 finalLive
  change Prepared s (step (move .rdx .r13) right) _ _ _
  rw [r, q, p]
  constructor
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, cursor, BitVec.add_assoc]
  · simpa only [BitVec.sub_eq_add_neg] using previous_address (s.regs.get .rsp) n positive
  · rfl
  · intro reg outNot leftNot rightNot
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm rightNot), Regs.get_set_ne _ _ _ _ (Ne.symm leftNot),
      Regs.get_set_ne _ _ _ _ (Ne.symm outNot)]

end Crypto.BlsFpPow.X86_64.Standard
