import Proofs.BlsFp2SignBit.RISCVStandardChildMemory

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

variable {base : Addr} {c : Invocation base} {upper : Bool} {actual : CPU}

private theorem add_aligned (a b : Addr) (modulus : Nat) (divides : modulus ∣ 2 ^ 64)
    (left : a.toNat % modulus = 0) (right : b.toNat % modulus = 0) : (a + b).toNat % modulus = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, left, right]
  simp

private theorem stack_natural (g : ChildPoint c upper actual) :
    (actual.reg 2#5).toNat = (c.cpu.reg 2#5).toNat - 128 := by
  rw [g.sp, frameBase, BitVec.toNat_sub]
  have room := c.stackRoom
  change (2 ^ 64 - 128 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 = _
  have bound := (c.cpu.reg 2#5).isLt
  rw [show 2 ^ 64 - 128 + (c.cpu.reg 2#5).toNat =
    (c.cpu.reg 2#5).toNat - 128 + 2 ^ 64 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem stack_aligned (g : ChildPoint c upper actual) : (actual.reg 2#5).toNat % 16 = 0 := by
  rw [stack_natural g]
  have align := c.stackAlign
  omega

private theorem stack_room (g : ChildPoint c upper actual) : 400 ≤ (actual.reg 2#5).toNat := by
  rw [stack_natural g]
  have room := c.stackRoom
  omega

private theorem output_aligned (g : ChildPoint c upper actual) :
    (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion actual).base.toNat % 8 = 0 := by
  rw [g.output_region, component_output_location, ← show actual.reg 2#5 = c.cpu.reg 2#5 - 128#64 from g.sp]
  exact add_aligned _ _ 8 (by decide) (by have h := stack_aligned g; omega) (by cases upper <;> decide)

private theorem input_aligned (g : ChildPoint c upper actual) :
    (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual).base.toNat % 8 = 0 := by
  rw [g.input_region]
  exact add_aligned _ _ 8 (by decide) c.inputAlign (by cases upper <;> decide)

set_option maxRecDepth 12000 in
noncomputable def ChildPoint.invocation (g : ChildPoint c upper actual) :
    Crypto.BlsFpSignBit.RISCV64.StandardCall.Invocation (signBase base) where
  cpu := g.view
  pc := g.pc
  images := g.code_loaded
  imageValid := fun r => c.imageValid (.sign r)
  executable := g.can_execute
  imageAlign := fun r => c.imageAlign (.sign r)
  stackAlign := by change (actual.reg 2#5).toNat % 16 = 0; exact stack_aligned g
  returnAlign := by
    change (actual.reg 1#5).toNat % 2 = 0
    rw [g.link]
    exact add_aligned _ _ 2 (by decide) (c.imageAlign .wrapper) (by cases upper <;> decide)
  outputAlign := by change (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion actual).base.toNat % 8 = 0; exact output_aligned g
  inputAlign := by change (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual).base.toNat % 8 = 0; exact input_aligned g
  constantsAlign := c.constantsAlign
  childConstantsAlign := c.childConstantsAlign
  stackRoom := by change 400 ≤ (actual.reg 2#5).toNat; exact stack_room g
  stackValid := by change (Crypto.BlsFpSignBit.RISCV64.StandardCall.stackRegion actual).Valid; rw [g.stack_region]; exact g.stack_valid
  inputValid := by change (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual).Valid; rw [g.input_region]; exact g.input_valid
  outputValid := by change (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion actual).Valid; rw [g.output_region]; exact g.slot_valid
  constantsValid := c.constantsValid
  childConstantsValid := c.childConstantsValid
  stackInput := fun p ⟨stk, inp⟩ =>
    c.scopeSeparated p (.inr (.inr (.inl (g.input_inside p inp)))) (.inr (g.stack_inside p stk))
  stackOutput := g.stack_slot
  outputInput := g.slot_input
  scopeSeparated := g.separated
  readInput := by
    intro p held
    change (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual).Contains p at held
    rw [g.input_region] at held
    exact g.read_byte p (g.input_held p held) (g.readInput p held)
  readChildConstants := fun p h => g.read_byte p (g.child_constant_held p h) (g.readChildConstants p h)
  readConstants := fun p h => g.read_byte p (g.constant_held p h) (g.readConstants p h)
  readStack := fun p h => g.read_byte p (.inr (.inr h)) (g.readStack p (g.stack_inside p h))
  writeStack := fun p h => g.write_byte p (.inr h) (g.writeStack p (g.stack_inside p h))
  writeOutput := fun p h => g.write_byte p (.inl h) (g.writeStack p (g.slot_inside p h))
  inputCanonical := by
    change (readLimbs g.view.mem (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual).base).value < _
    rw [g.input_region, g.read_limbs _ g.input_valid g.input_held (by decide : 48 ≤ 48)]
    exact g.canonical
  constants := (g.read_limbs _ c.constantsValid g.constant_held (by decide : 48 ≤ 56)).trans g.constants
  inverse := (g.read_word _ c.constantsValid g.constant_held 48 (by decide : 48 + 8 ≤ 56)).trans g.inverse
  childConstants := (g.read_limbs _ c.childConstantsValid g.child_constant_held (by decide : 48 ≤ 56)).trans g.childConstants
  childInverse := (g.read_word _ c.childConstantsValid g.child_constant_held 48 (by decide : 48 + 8 ≤ 56)).trans g.childInverse
  permissions := g.view_permissions

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
