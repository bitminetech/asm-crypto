import Proofs.BlsFp2SignBit.ARMStandardResources

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)

abbrev childScope (base : Word) (actual : State) := Crypto.BlsFpSignBit.ARM64.StandardCall.scope (signBase base) actual

noncomputable def ChildPoint.view {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) := childView (childScope base actual) actual

theorem ChildPoint.stack_region {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion actual = childStack parent.cpu := child_stack_geometry _ _ g.stack

theorem ChildPoint.input_region {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion actual = coefficient parent.cpu upper := by
  unfold Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion
  rw [g.input]
  cases upper <;> rfl

theorem ChildPoint.output_region {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion actual = signSlot parent.cpu upper := by
  unfold Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion
  rw [g.output]
  rfl

theorem ChildPoint.coefficient_valid {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) : (coefficient parent.cpu upper).Valid := by
  unfold coefficient
  exact slice_valid parent.inputValid (by decide) (by cases upper <;> simp [inputRegion, coefficientBytes])

theorem ChildPoint.slot_valid {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) : (signSlot parent.cpu upper).Valid := by
  unfold signSlot
  exact slice_valid parent.stackValid (by decide) (by cases upper <;> simp [stackRegion])

theorem ChildPoint.component_stack_valid {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) : (childStack parent.cpu).Valid :=
  slice_valid parent.stackValid (by decide) (by change 0 + 320 ≤ 432; decide)

theorem ChildPoint.coefficient_inside {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) (p : Word) (inside : (coefficient parent.cpu upper).Contains p) :
    (inputRegion parent.cpu).Contains p := by
  apply slice_subset parent.inputValid (by decide : 0 < coefficientBytes) _ p inside
  cases upper <;> simp [inputRegion, coefficientBytes]

theorem ChildPoint.slot_inside {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) (p : Word) (inside : (signSlot parent.cpu upper).Contains p) :
    (stackRegion parent.cpu).Contains p := by
  apply slice_subset parent.stackValid (by decide : 0 < 8) _ p inside
  cases upper <;> simp [stackRegion]

theorem ChildPoint.stack_inside {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) (p : Word) (inside : (childStack parent.cpu).Contains p) :
    (stackRegion parent.cpu).Contains p := slice_subset parent.stackValid (by decide) (by change 0 + 320 ≤ 432; decide) p inside

theorem ChildPoint.stack_slot {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) : (childStack parent.cpu).Disjoint (signSlot parent.cpu upper) :=
  slice_disjoint parent.stackValid (by change 0 < 432; decide)
    (by cases upper <;> simp [stackRegion]) (by cases upper <;> decide)

theorem ChildPoint.shared_inside {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) (p : Word) : (childScope base actual).shared p → (scope base parent.cpu).shared p := by
  intro inside
  rcases inside with sign | canonical | mul | pool | child | ⟨input, _⟩
  · exact .inr (.inl sign)
  · exact .inr (.inr (.inl canonical))
  · exact .inr (.inr (.inr (.inl mul)))
  · exact .inr (.inr (.inr (.inr (.inl pool))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr child)))))
  · rw [g.input_region] at input
    exact .inr (.inr (.inr (.inr (.inr (.inl (g.coefficient_inside p input))))))

theorem ChildPoint.exclusive_inside {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) (p : Word) : (childScope base actual).exclusive p → (stackRegion parent.cpu).Contains p := by
  intro inside
  rcases inside with stack | slot
  · rw [g.stack_region] at stack
    exact g.stack_inside p stack
  · rw [g.output_region] at slot
    exact g.slot_inside p slot

theorem ChildPoint.borrow_agrees {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) : SameCellsOn (childScope base actual).protected g.view.mem actual.mem :=
  child_agrees _ _

theorem ChildPoint.view_permissions {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) : ScopedPermissions (childScope base actual) g.view.mem := by
  apply child_permissions
  rintro p (shared | exclusive) writable
  · rw [g.actualPerms p] at writable
    exact (parent.separated p (parent.permissions.write p writable) (g.shared_inside p shared)).elim
  · exact exclusive

end Crypto.BlsFp2SignBit.ARM64.StandardCall
