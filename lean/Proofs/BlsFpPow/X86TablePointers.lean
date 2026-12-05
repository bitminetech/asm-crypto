import Proofs.BlsFpPow.X86Product

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord move move_effect)

def tableAddressAt (sp : Val) (n : Nat) : Val := sp + BitVec.ofNat 64 (48 + 48 * n)

def setCounter (value : Val) : Instr := ⟨.mov .d (.reg .r12) (.imm value), 6⟩
def tableInit : List Instr := [leaWord .r13 .rsp 144#64 8, setCounter 2#64]
def tableArgs : List Instr := [move .rdi .r13, leaWord .rsi .r13 (-48#64) 4, leaWord .rdx .rsp 96#64 5]
def squareArgs : List Instr := [leaWord .rdi .rsp 0#64 4, leaWord .rsi .rsp 0#64 4, leaWord .rdx .rsp 0#64 4]
def writeArgs : List Instr := [leaWord .rcx .rsp 0#64 4, leaWord .rdx .rbx 0#64 3]

set_option maxRecDepth 16000 in
theorem argument_sites :
    checkedFragment 173 tableInit = true ∧ checkedFragment 187 tableArgs = true ∧
    checkedFragment 426 squareArgs = true ∧ checkedFragment 443 squareArgs = true ∧
    checkedFragment 460 squareArgs = true ∧ checkedFragment 477 squareArgs = true ∧
    checkedFragment 218 [setCounter 95#64] = true ∧ checkedFragment 549 writeArgs = true := by decide +kernel

structure Prepared (s t : Cpu) (dest lhs rhs : Val) (length : Val) : Prop where
  output : t.regs.get .rdi = dest
  left : t.regs.get .rsi = lhs
  right : t.regs.get .rdx = rhs
  stack : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + length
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
      (tableAddressAt (s.regs.get .rsp) (n - 1)) (tableAddressAt (s.regs.get .rsp) 1) 12#64 := by
  let output := step (move .rdi .r13) s
  let left := step (leaWord .rsi .r13 (-48#64) 4) output
  have p : output = _ := move_effect s .rdi .r13 live
  have nextLive : output.ms = none := (congrArg Cpu.ms p).trans live
  have q : left = _ := lea_word_effect output .rsi .r13 (-48#64) 4 nextLive
  have finalLive : left.ms = none := (congrArg Cpu.ms q).trans nextLive
  have r := lea_word_effect left .rdx .rsp 96#64 5 finalLive
  change Prepared s (step (leaWord .rdx .rsp 96#64 5) left) _ _ _ _
  rw [r, q, p]
  constructor
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, cursor, BitVec.add_assoc]
  · simpa only [BitVec.sub_eq_add_neg] using previous_address (s.regs.get .rsp) n positive
  · rfl
  · intro reg outNot leftNot rightNot
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm rightNot), Regs.get_set_ne _ _ _ _ (Ne.symm leftNot),
      Regs.get_set_ne _ _ _ _ (Ne.symm outNot)]

set_option maxRecDepth 12000 in
theorem prepare_square (s : Cpu) (live : s.ms = none) :
    Prepared s (execute squareArgs s) (s.regs.get .rsp) (s.regs.get .rsp) (s.regs.get .rsp) 12#64 := by
  let output := step (leaWord .rdi .rsp 0#64 4) s
  let left := step (leaWord .rsi .rsp 0#64 4) output
  have p : output = _ := lea_word_effect s .rdi .rsp 0#64 4 live
  have q : left = _ := lea_word_effect output .rsi .rsp 0#64 4 ((congrArg Cpu.ms p).trans live)
  have finalLive := (congrArg Cpu.ms q).trans ((congrArg Cpu.ms p).trans live)
  have r := lea_word_effect left .rdx .rsp 0#64 4 finalLive
  change Prepared s (step (leaWord .rdx .rsp 0#64 4) left) _ _ _ _
  rw [r, q, p]
  constructor
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  intro reg outNot leftNot rightNot
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm rightNot), Regs.get_set_ne _ _ _ _ (Ne.symm leftNot),
    Regs.get_set_ne _ _ _ _ (Ne.symm outNot)]

end Crypto.BlsFpPow.X86_64
