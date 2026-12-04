import Proofs.ModularAdd.LimbArithmetic
import Proofs.Poly1305.X86Emit

namespace Crypto.P256.ModAdd.X86_64

open X86
open Crypto.Poly1305 (addWord_result)

theorem borrow_order (a b : Word) (carry : Bool) :
    (subWord a b carry).2 = decide (a.toNat < b.toNat + carry.toNat) := by
  have value := subWord_value a b carry
  have fit := (subWord a b carry).1.isLt
  cases flag : (subWord a b carry).2
  · rw [flag] at value
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at value
    exact (decide_eq_false_iff_not.mpr (by omega)).symm
  · rw [flag] at value
    simp only [Bool.toNat_true, Nat.mul_one] at value
    exact (decide_eq_true (by
      simp only [B] at value
      omega)).symm

private theorem sbb_word (a b : Word) (borrow : Bool) :
    Flags.sbbResult .q a b borrow = (subWord a b borrow).1 := by
  change Flags.sbbResult .q a b borrow = (Crypto.Poly1305.addWord a (~~~b) (!borrow)).1
  rw [addWord_result]
  have nowrap (x : Word) : Value.trunc .q x = x := by simp
  simp only [Flags.sbbResult, nowrap, Flags.carryVal]
  cases borrow
  · change a - b - 0#64 = a + ~~~b + 1#64
    rw [BitVec.sub_zero, BitVec.add_assoc, ← BitVec.neg_eq_not_add, BitVec.add_neg_eq_sub]
  · change a - b - 1#64 = a + ~~~b + 0#64
    rw [BitVec.add_zero, BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg a b,
      BitVec.sub_eq_add_neg (a + -b) _, BitVec.sub_eq_add_neg (-b) _, BitVec.add_assoc]

private theorem sub_word (a b : Word) : Flags.subResult .q a b = (subWord a b false).1 := by
  simpa [Flags.sbbResult, Flags.subResult, Flags.carryVal] using sbb_word a b false

theorem sbb_borrow (a b : Word) (carry : Bool) (old : Flags) :
    (Flags.sbb .q a b carry old).cf = (subWord a b carry).2 := by
  rw [borrow_order]
  cases carry <;> simp [Flags.sbb, Flags.sbbCF, Value.uval]

theorem sub_borrow (a b : Word) (old : Flags) :
    (Flags.sub .q a b old).cf = (subWord a b false).2 := by
  rw [borrow_order]
  simp [Flags.sub, Flags.subCF, Value.uval]

theorem step_sub_operand (s : Cpu) (dst : GPR) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : (Op.bin .sub .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .sub .q (.reg dst) src, len⟩ s =
      let a := s.regs.get dst
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
      ((s.setFlags (Flags.sub .q a b s.flags)).setReg .q dst (subWord a b false).1).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  have shape : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, shape, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, sub_word]

theorem step_sbb_operand (s : Cpu) (dst : GPR) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : (Op.bin .sbb .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .sbb .q (.reg dst) src, len⟩ s =
      let a := s.regs.get dst
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
      ((s.setFlags (Flags.sbb .q a b s.flags.cf s.flags)).setReg .q dst (subWord a b s.flags.cf).1).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  have shape : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, shape, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, sbb_word]

end Crypto.P256.ModAdd.X86_64
