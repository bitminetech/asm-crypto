import Proofs.BlsG1Mul.ARMStandardWorkspace

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def initSlotX (s : State) : Region := ⟨s.sp+144#64, 48⟩
def initSlotY (s : State) : Region := ⟨s.sp+192#64, 48⟩
def initSlotZ (s : State) : Region := ⟨s.sp+240#64, 48⟩

theorem initSlotX_slice (s : State) : initSlotX s = slice (activeStack s) 1568 48 := by
  unfold initSlotX slice activeStack; congr 1; bv_omega

theorem initSlotY_slice (s : State) : initSlotY s = slice (activeStack s) 1616 48 := by
  unfold initSlotY slice activeStack; congr 1; bv_omega

theorem initSlotZ_slice (s : State) : initSlotZ s = slice (activeStack s) 1664 48 := by
  unfold initSlotZ slice activeStack; congr 1; bv_omega

theorem initSlot_facts (s : State) (valid : (activeStack s).Valid) :
    (initSlotX s).Valid ∧ (initSlotY s).Valid ∧ (initSlotZ s).Valid ∧
    (initSlotX s).Disjoint (initSlotY s) ∧ (initSlotX s).Disjoint (initSlotZ s) ∧
    (initSlotY s).Disjoint (initSlotZ s) := by
  rw [initSlotX_slice, initSlotY_slice, initSlotZ_slice]
  refine ⟨slice_valid _ _ _ valid (by change _ ≤ 1856; decide) (by decide),
    slice_valid _ _ _ valid (by change _ ≤ 1856; decide) (by decide),
    slice_valid _ _ _ valid (by change _ ≤ 1856; decide) (by decide), ?_, ?_, ?_⟩
  all_goals exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1856; decide) (by decide) (by decide)

theorem initSlot_inside (s : State) (valid : (activeStack s).Valid) :
    (∀ p, (initSlotX s).Contains p → (activeStack s).Contains p) ∧
    (∀ p, (initSlotY s).Contains p → (activeStack s).Contains p) ∧
    (∀ p, (initSlotZ s).Contains p → (activeStack s).Contains p) := by
  rw [initSlotX_slice, initSlotY_slice, initSlotZ_slice]
  exact ⟨slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide),
    slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide),
    slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide)⟩

#print axioms initSlot_facts
#print axioms initSlot_inside
end Crypto.BlsG1Mul.ARM64.Standard
