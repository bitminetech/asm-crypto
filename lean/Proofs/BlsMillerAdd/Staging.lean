import Proofs.BlsMillerAdd.Output
import Proofs.BlsMiller.Stack

set_option autoImplicit false
namespace Crypto.BlsMillerAdd

open Crypto.BlsMiller (Layout)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

def inputRegion (l : Layout) (second : Bool) : Region :=
  pointRegion (if second then l.work else l.work + 288#64)

variable {l : Layout}

theorem staged_slice (l : Layout) (second : Bool) :
    inputRegion l second = slice (l.bank .work) (if second then 0 else 288) 288 := by
  cases second <;> simp [inputRegion, pointRegion, slice, Layout.bank]

theorem staged_width (l : Layout) (second : Bool) :
    (if second then 0 else 288) + 288 ≤ (l.bank .work).bytes := by
  cases second <;> cases kind : l.addition <;> simp [Layout.bank, kind]

theorem staged_valid (v : l.Valid) (second : Bool) : (inputRegion l second).Valid := by
  rw [staged_slice]
  exact slice_valid _ _ _ (v.valid .work) (staged_width l second) (by decide)

theorem staged_inside (v : l.Valid) (second : Bool) (p : Word) :
    (inputRegion l second).Contains p → (l.bank .work).Contains p := by
  rw [staged_slice]
  exact slice_inside _ _ _ (v.valid .work) (staged_width l second) (by decide) p

theorem staged_disjoint (v : l.Valid) : (inputRegion l true).Disjoint (inputRegion l false) := by
  rw [staged_slice, staged_slice]
  exact slices_disjoint _ 0 288 288 288 (v.valid .work) (by decide)
    (staged_width l false) (by decide) (by decide)

theorem child_separation (v : l.Valid) (side : Bool) :
    l.spill.Disjoint (inputRegion l side) ∧ (l.bank .state).Disjoint (inputRegion l side) ∧
    (l.bank .line).Disjoint (inputRegion l side) :=
  ⟨fun p hit => v.spill .work p ⟨hit.1, staged_inside v side p hit.2⟩,
   fun p hit => v.disjoint .state .work (by decide) p ⟨hit.1, staged_inside v side p hit.2⟩,
   fun p hit => v.disjoint .line .work (by decide) p ⟨hit.1, staged_inside v side p hit.2⟩⟩

#print axioms staged_slice
#print axioms staged_width
#print axioms staged_valid
#print axioms staged_inside
#print axioms staged_disjoint
#print axioms child_separation

end Crypto.BlsMillerAdd
