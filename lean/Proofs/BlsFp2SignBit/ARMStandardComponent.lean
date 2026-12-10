import Proofs.BlsFp2SignBit.ARMStandardChildMemory
import Proofs.BlsFpSignBit.ARMStandardTrace

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}

private theorem ChildPoint.stack_other (g : ChildPoint parent upper actual) (r : Region)
    (shared : ∀ p, r.Contains p → (scope base parent.cpu).shared p) :
    (Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion actual).Disjoint r := by
  rintro p ⟨stack, other⟩
  rw [g.stack_region] at stack
  exact parent.separated p (.inl (g.stack_inside p stack)) (shared p other)

private theorem ChildPoint.slot_other (g : ChildPoint parent upper actual) (r : Region)
    (shared : ∀ p, r.Contains p → (scope base parent.cpu).shared p) :
    (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion actual).Disjoint r := by
  rintro p ⟨slot, other⟩
  rw [g.output_region] at slot
  exact parent.separated p (.inl (g.slot_inside p slot)) (shared p other)

private theorem ChildPoint.input_shared (g : ChildPoint parent upper actual) (p : Word)
    (inside : (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion actual).Contains p) : (scope base parent.cpu).shared p := by
  rw [g.input_region] at inside
  exact .inr (.inr (.inr (.inr (.inr (.inl (g.coefficient_inside p inside))))))

private theorem add_aligned (a b : Word) (alignment : Nat) (divides : alignment ∣ 2 ^ 64)
    (h₁ : a.toNat % alignment = 0) (h₂ : b.toNat % alignment = 0) :
    (a + b).toNat % alignment = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, h₁, h₂]
  simp

private theorem ChildPoint.link_aligned (g : ChildPoint parent upper actual) :
    (actual.readReg64 .lr).toNat % 4 = 0 := by
  rw [g.link]
  exact add_aligned _ _ 4 (by decide) (codeLoaded_iff.mp parent.wrapperLoaded).1 (by cases upper <;> decide)

private theorem ChildPoint.stack_aligned (g : ChildPoint parent upper actual) : actual.spAligned = true := by
  unfold State.spAligned
  rw [g.stack, parent.frame_aligned]
  rfl

private theorem ChildPoint.input_aligned (g : ChildPoint parent upper actual) :
    (coefficient parent.cpu upper).base.toNat % 8 = 0 := by
  rw [coefficient_geometry]
  exact add_aligned _ _ 8 (by decide) parent.inputAligned (by cases upper <;> decide)

private theorem ChildPoint.output_aligned (g : ChildPoint parent upper actual) :
    (signSlot parent.cpu upper).base.toNat % 8 = 0 := by
  rw [sign_slot_geometry, ← g.stack]
  have ok := congrArg BitVec.toNat (beq_iff_eq.mp g.stack_aligned)
  rw [BitVec.toNat_and] at ok
  change actual.sp.toNat &&& (2 ^ 4 - 1) = 0 at ok
  rw [Nat.and_two_pow_sub_one_eq_mod] at ok
  have aligned : actual.sp.toNat % 8 = 0 := by omega
  exact add_aligned _ _ 8 (by decide) aligned (by cases upper <;> decide)

noncomputable def ChildPoint.invocation (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.ARM64.StandardCall.Invocation (signBase base) where
  cpu := g.view
  live := g.running
  pc := g.callPC
  image := g.sign_code_loaded
  canonicalImage := g.canonical_code_loaded
  multiplyImage := g.multiply_code_loaded
  returnAligned := g.link_aligned
  stackAligned := g.stack_aligned
  outputAligned := by change (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion actual).base.toNat % 8 = 0; rw [g.output_region]; exact g.output_aligned
  inputAligned := by change (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion actual).base.toNat % 8 = 0; rw [g.input_region]; exact g.input_aligned
  constantAligned := parent.poolAligned
  childConstantAligned := parent.childPoolAligned
  codeValid := parent.signValid
  canonicalValid := parent.canonicalValid
  multiplyValid := parent.multiplyValid
  constantsValid := parent.poolValid
  childConstantsValid := parent.childPoolValid
  stackValid := by change (Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion actual).Valid; rw [g.stack_region]; exact g.component_stack_valid
  inputValid := by change (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion actual).Valid; rw [g.input_region]; exact g.coefficient_valid
  outputValid := by change (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion actual).Valid; rw [g.output_region]; exact g.slot_valid
  stackCode := g.stack_other _ (fun _ h => .inr (.inl h))
  stackCanonical := g.stack_other _ (fun _ h => .inr (.inr (.inl h)))
  stackMultiply := g.stack_other _ (fun _ h => .inr (.inr (.inr (.inl h))))
  stackConstants := g.stack_other _ (fun _ h => .inr (.inr (.inr (.inr (.inl h)))))
  stackChildConstants := g.stack_other _ (fun _ h => .inr (.inr (.inr (.inr (.inr (.inr h))))))
  stackInput := g.stack_other _ g.input_shared
  stackOutput := by
    change (Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion actual).Disjoint (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion actual)
    rw [g.stack_region, g.output_region]
    exact g.stack_slot
  outputCode := g.slot_other _ (fun _ h => .inr (.inl h))
  outputCanonical := g.slot_other _ (fun _ h => .inr (.inr (.inl h)))
  outputMultiply := g.slot_other _ (fun _ h => .inr (.inr (.inr (.inl h))))
  outputConstants := g.slot_other _ (fun _ h => .inr (.inr (.inr (.inr (.inl h)))))
  outputChildConstants := g.slot_other _ (fun _ h => .inr (.inr (.inr (.inr (.inr (.inr h))))))
  outputInput := g.slot_other _ g.input_shared
  readInput := by
    intro p h
    have apart := g.slot_other _ g.input_shared
    apply g.read_byte p (.inl (.inr (.inr (.inr (.inr (.inr ⟨h, fun slot => apart p ⟨slot, h⟩⟩))))))
    change (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion actual).Contains p at h
    rw [g.input_region] at h
    exact g.inputRead p h
  readChildConstants := fun p h => g.read_byte p (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (g.childPoolRead p h)
  readConstants := fun p h => g.read_byte p (.inl (.inr (.inr (.inr (.inl h))))) (g.poolRead p h)
  readStack := by
    intro p h
    apply g.read_byte p (.inr (.inl h))
    exact g.stackRead p (g.exclusive_inside p (.inl h))
  writeStack := fun p h => g.write_byte p (.inl h) (g.stackWrite p (g.exclusive_inside p (.inl h)))
  writeOutput := fun p h => g.write_byte p (.inr h) (g.stackWrite p (g.exclusive_inside p (.inr h)))
  inputCanonical := by
    change (readWords g.view.mem (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion actual).base).value < _
    rw [g.input_region]
    have inside (p : Word) (h : (coefficient parent.cpu upper).Contains p) :
        (childScope base actual).protected p := by
      have apart := g.slot_other _ g.input_shared
      rw [← g.input_region] at h
      exact .inl (.inr (.inr (.inr (.inr (.inr ⟨h, fun slot => apart p ⟨slot, h⟩⟩)))))
    rw [g.read_words _ g.coefficient_valid inside (by change 48 ≤ 48; decide)]
    exact g.canonical
  constantsMatch := by
    have held (p : Word) (h : (constantPool base).Contains p) : (childScope base actual).protected p :=
      .inl (.inr (.inr (.inr (.inl h))))
    exact (g.read_words _ parent.poolValid held (by change 48 ≤ 56; decide)).trans g.modulusMatch
  inverseMatch := by
    have held (p : Word) (h : (constantPool base).Contains p) : (childScope base actual).protected p :=
      .inl (.inr (.inr (.inr (.inl h))))
    exact (g.read_word _ parent.poolValid held 48 (by change 48 + 8 ≤ 56; decide)).trans g.inverseMatch
  childConstantsMatch := by
    have held (p : Word) (h : (childPool base).Contains p) : (childScope base actual).protected p :=
      .inl (.inr (.inr (.inr (.inr (.inl h)))))
    exact (g.read_words _ parent.childPoolValid held (by change 48 ≤ 56; decide)).trans g.childModulusMatch
  childInverseMatch := by
    have held (p : Word) (h : (childPool base).Contains p) : (childScope base actual).protected p :=
      .inl (.inr (.inr (.inr (.inr (.inl h)))))
    exact (g.read_word _ parent.childPoolValid held 48 (by change 48 + 8 ≤ 56; decide)).trans g.childInverseMatch
  permissions := g.view_permissions

end Crypto.BlsFp2SignBit.ARM64.StandardCall
