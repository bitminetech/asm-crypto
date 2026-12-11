import Proofs.BlsFp2Sgn0.ARMResources
import Proofs.BlsFp2SignBit.ARMBorrow

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.BlsFp2SignBit.ARM64 (childView child_agrees child_permissions)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

abbrev childScope (base : Word) (actual : State) := Crypto.BlsFpCanonical.ARM64.StandardCall.scope (canonicalBase base) actual

noncomputable def ChildPoint.view {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (_ : ChildPoint parent upper actual) := childView (childScope base actual) actual

theorem ChildPoint.stack_region {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.stackRegion actual = childStack parent.cpu := child_stack_geometry _ _ g.stack

theorem ChildPoint.input_region {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.inputRegion actual = coefficient parent.cpu upper := by
  unfold Crypto.BlsFpCanonical.ARM64.StandardCall.inputRegion
  rw [g.input]
  cases upper <;> rfl

theorem ChildPoint.output_region {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion actual = scratch parent.cpu := by
  unfold Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion
  rw [g.output]
  rfl

variable {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}

private theorem coefficient_fit (upper : Bool) : (if upper then 48 else 0) + 48 ≤ 96 := by cases upper <;> decide

theorem ChildPoint.coefficient_valid (_ : ChildPoint parent upper actual) : (coefficient parent.cpu upper).Valid :=
  regionSlice_valid _ _ _ parent.inputValid (coefficient_fit upper)

theorem ChildPoint.slot_valid (_ : ChildPoint parent upper actual) : (scratch parent.cpu).Valid :=
  regionSlice_valid _ _ _ parent.stackValid (by decide : 176 + 48 ≤ 320)

theorem ChildPoint.component_stack_valid (_ : ChildPoint parent upper actual) : (childStack parent.cpu).Valid :=
  regionSlice_valid _ _ _ parent.stackValid (by decide : 0 + 176 ≤ 320)

theorem ChildPoint.coefficient_inside (_ : ChildPoint parent upper actual) (p : Word)
    (inside : (coefficient parent.cpu upper).Contains p) : (inputRegion parent.cpu).Contains p :=
  regionSlice_inside _ _ _ parent.inputValid (coefficient_fit upper) p inside

theorem ChildPoint.slot_inside (_ : ChildPoint parent upper actual) (p : Word)
    (inside : (scratch parent.cpu).Contains p) : (stackRegion parent.cpu).Contains p :=
  regionSlice_inside _ _ _ parent.stackValid (by decide : 176 + 48 ≤ 320) p inside

theorem ChildPoint.stack_inside (_ : ChildPoint parent upper actual) (p : Word)
    (inside : (childStack parent.cpu).Contains p) : (stackRegion parent.cpu).Contains p :=
  regionSlice_inside _ _ _ parent.stackValid (by decide : 0 + 176 ≤ 320) p inside

theorem ChildPoint.stack_slot (_ : ChildPoint parent upper actual) : (childStack parent.cpu).Disjoint (scratch parent.cpu) :=
  regionSlices_disjoint _ _ _ _ _ parent.stackValid (by decide : 0 + 176 ≤ 176) (by decide : 176 + 48 ≤ 320)

theorem ChildPoint.shared_inside {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}
    (g : ChildPoint parent upper actual) (p : Word) : (childScope base actual).shared p → (scope base parent.cpu).shared p := by
  intro inside
  rcases inside with canonical | mul | pool | ⟨input, _⟩
  · exact .inr (.inl canonical)
  · exact .inr (.inr (.inl mul))
  · exact .inr (.inr (.inr (.inl pool)))
  · rw [g.input_region] at input
    exact .inr (.inr (.inr (.inr (g.coefficient_inside p input))))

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

end Crypto.BlsFp2Sgn0.ARM64
