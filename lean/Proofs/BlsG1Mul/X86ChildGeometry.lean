import Proofs.BlsG1Mul.X86StandardChildSites
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

-- The active caller frame plus the deepest standard point-add child frame.
def childWorkspace (sp : Val) : Region := ⟨sp - 1392#64,1824⟩
def addStack (sp : Val) : Region := ⟨sp - 1392#64,1384⟩
def doubleStack (sp : Val) : Region := ⟨sp - 608#64,600⟩
def callSlot (sp : Val) : Region := ⟨sp - 8#64,8⟩

theorem geometry_slices (sp : Val) :
    addStack sp = slice (childWorkspace sp) 0 1384 ∧
    doubleStack sp = slice (childWorkspace sp) 784 600 ∧
    callSlot sp = slice (childWorkspace sp) 1384 8 ∧
    pointRegion sp = slice (childWorkspace sp) 1392 144 ∧
    pointRegion (sp+144#64) = slice (childWorkspace sp) 1536 144 ∧
    pointRegion (sp+288#64) = slice (childWorkspace sp) 1680 144 := by
  unfold addStack doubleStack callSlot childWorkspace pointRegion slice
  simp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> congr 1 <;> bv_omega

theorem workspace_regions_valid (sp : Val) (valid : (childWorkspace sp).Valid) :
    (addStack sp).Valid ∧ (doubleStack sp).Valid ∧ (callSlot sp).Valid ∧
    (pointRegion sp).Valid ∧ (pointRegion (sp+144#64)).Valid ∧ (pointRegion (sp+288#64)).Valid := by
  rcases geometry_slices sp with ⟨a,b,c,d,e,f⟩
  rw [a,b,c,d,e,f]
  exact ⟨slice_valid _ _ _ valid (by change _ ≤ 1824; decide) (by decide),slice_valid _ _ _ valid (by change _ ≤ 1824; decide) (by decide),
    slice_valid _ _ _ valid (by change _ ≤ 1824; decide) (by decide),slice_valid _ _ _ valid (by change _ ≤ 1824; decide) (by decide),
    slice_valid _ _ _ valid (by change _ ≤ 1824; decide) (by decide),slice_valid _ _ _ valid (by change _ ≤ 1824; decide) (by decide)⟩

theorem workspace_regions_disjoint (sp : Val) (valid : (childWorkspace sp).Valid) :
    (addStack sp).Disjoint (callSlot sp) ∧
    (addStack sp).Disjoint (pointRegion sp) ∧
    (addStack sp).Disjoint (pointRegion (sp+144#64)) ∧
    (addStack sp).Disjoint (pointRegion (sp+288#64)) ∧
    (doubleStack sp).Disjoint (callSlot sp) ∧
    (doubleStack sp).Disjoint (pointRegion sp) ∧
    (doubleStack sp).Disjoint (pointRegion (sp+288#64)) ∧
    (callSlot sp).Disjoint (pointRegion sp) ∧
    (callSlot sp).Disjoint (pointRegion (sp+144#64)) ∧
    (callSlot sp).Disjoint (pointRegion (sp+288#64)) ∧
    (pointRegion sp).Disjoint (pointRegion (sp+144#64)) ∧
    (pointRegion sp).Disjoint (pointRegion (sp+288#64)) ∧
    (pointRegion (sp+144#64)).Disjoint (pointRegion (sp+288#64)) := by
  rcases geometry_slices sp with ⟨a,b,c,d,e,f⟩
  rw [a,b,c,d,e,f]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1824; decide) (by decide) (by decide)


theorem workspace_regions_inside (sp : Val) (valid : (childWorkspace sp).Valid) :
    (∀ p, (addStack sp).Contains p → (childWorkspace sp).Contains p) ∧
    (∀ p, (doubleStack sp).Contains p → (childWorkspace sp).Contains p) ∧
    (∀ p, (callSlot sp).Contains p → (childWorkspace sp).Contains p) ∧
    (∀ p, (pointRegion sp).Contains p → (childWorkspace sp).Contains p) ∧
    (∀ p, (pointRegion (sp+144#64)).Contains p → (childWorkspace sp).Contains p) ∧
    (∀ p, (pointRegion (sp+288#64)).Contains p → (childWorkspace sp).Contains p) := by
  rcases geometry_slices sp with ⟨a,b,c,d,e,f⟩
  rw [a,b,c,d,e,f]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro p hit <;>
    exact slice_inside _ _ _ valid (by change _ ≤ 1824; decide) (by decide) p hit

#print axioms workspace_regions_inside

#print axioms geometry_slices
#print axioms workspace_regions_valid
#print axioms workspace_regions_disjoint
end Crypto.BlsG1Mul.Standard.X86_64
