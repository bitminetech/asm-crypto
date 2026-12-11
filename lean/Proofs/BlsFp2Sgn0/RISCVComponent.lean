import Proofs.BlsFp2Sgn0.RISCVChildMemory

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpCanonical.RISCV64 (frameBase)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

variable {base : Addr} {c : Invocation base} {upper : Bool} {actual : CPU}

private theorem add_aligned (a b : Addr) (modulus : Nat) (divides : modulus ∣ 2 ^ 64)
    (left : a.toNat % modulus = 0) (right : b.toNat % modulus = 0) : (a + b).toNat % modulus = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, left, right]
  simp

private theorem stack_natural (g : ChildPoint c upper actual) :
    (actual.reg 2#5).toNat = (c.cpu.reg 2#5).toNat - 160 := by
  rw [g.sp, frameBase, BitVec.toNat_sub]
  have room := c.stackRoom
  change (2 ^ 64 - 160 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 = _
  have bound := (c.cpu.reg 2#5).isLt
  rw [show 2 ^ 64 - 160 + (c.cpu.reg 2#5).toNat =
    (c.cpu.reg 2#5).toNat - 160 + 2 ^ 64 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem stack_aligned (g : ChildPoint c upper actual) : (actual.reg 2#5).toNat % 16 = 0 := by
  rw [stack_natural g]
  have align := c.stackAlign
  omega

private theorem stack_room (g : ChildPoint c upper actual) : 240 ≤ (actual.reg 2#5).toNat := by
  rw [stack_natural g]
  have room := c.stackRoom
  omega

private theorem output_aligned (g : ChildPoint c upper actual) :
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion actual).base.toNat % 8 = 0 := by
  rw [g.output_region, scratch_location, ← show actual.reg 2#5 = c.cpu.reg 2#5 - 160#64 from g.sp]
  have h := stack_aligned g
  omega

private theorem input_aligned (g : ChildPoint c upper actual) :
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual).base.toNat % 8 = 0 := by
  rw [g.input_region]
  exact add_aligned _ _ 8 (by decide) c.inputAlign (by cases upper <;> decide)

set_option maxRecDepth 12000 in
noncomputable def ChildPoint.invocation (g : ChildPoint c upper actual) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.Invocation (canonicalBase base) where
  cpu := g.view
  pc := g.pc
  image := g.code_loaded
  imageValid := fun r => c.imageValid (.canonical r)
  executable := g.can_execute
  codeAlign := c.imageAlign (.canonical .canonical)
  multiplyAlign := c.imageAlign (.canonical .multiply)
  stackAlign := by change (actual.reg 2#5).toNat % 16 = 0; exact stack_aligned g
  returnAlign := by
    change (actual.reg 1#5).toNat % 2 = 0
    rw [g.link]
    exact add_aligned _ _ 2 (by decide) (c.imageAlign .beforeFlag) (by cases upper <;> decide)
  outputAlign := by change (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion actual).base.toNat % 8 = 0; exact output_aligned g
  inputAlign := by change (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual).base.toNat % 8 = 0; exact input_aligned g
  constantAlign := c.constantsAlign
  stackRoom := by change 240 ≤ (actual.reg 2#5).toNat; exact stack_room g
  stackValid := by change (Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion actual).Valid; rw [g.stack_region]; exact g.stack_valid
  inputValid := by change (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual).Valid; rw [g.input_region]; exact g.input_valid
  outputValid := by change (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion actual).Valid; rw [g.output_region]; exact g.slot_valid
  constantValid := c.constantsValid
  stackInput := fun p ⟨stk, inp⟩ =>
    c.scopeSeparated p (.inr (.inr (g.input_inside p inp))) (.inr (g.stack_inside p stk))
  stackOutput := g.stack_slot
  disjoint := g.slot_input
  scopeSeparated := g.separated
  readInput := by
    intro p held
    change (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual).Contains p at held
    rw [g.input_region] at held
    exact g.read_byte p (g.input_held p held) (g.readInput p held)
  readConstants := fun p h => g.read_byte p (g.constant_held p h) (g.readConstants p h)
  readStack := fun p h => g.read_byte p (.inr (.inr h)) (g.readStack p (g.stack_inside p h))
  writeStack := fun p h => g.write_byte p (.inr h) (g.writeStack p (g.stack_inside p h))
  writeOutput := fun p h => g.write_byte p (.inl h) (g.writeStack p (g.slot_inside p h))
  inputCanonical := by
    change (readLimbs g.view.mem (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual).base).value < _
    rw [g.input_region, g.read_limbs _ g.input_valid g.input_held (by decide : 48 ≤ 48)]
    exact g.canonical
  constants := (g.read_limbs _ c.constantsValid g.constant_held (by decide : 48 ≤ 56)).trans g.constants
  inverse := (g.read_word _ c.constantsValid g.constant_held 48 (by decide : 48 + 8 ≤ 56)).trans g.inverse

end Crypto.BlsFp2Sgn0.RISCV64
