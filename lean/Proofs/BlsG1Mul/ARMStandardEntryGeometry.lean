import Proofs.BlsG1Mul.ARMStandardWorkspace

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def entrySlotX (s : State) : Region := ⟨s.sp+0#64, 48⟩
def entrySlotY (s : State) : Region := ⟨s.sp+48#64, 48⟩
def entrySlotZ (s : State) : Region := ⟨s.sp+96#64, 48⟩

theorem entrySlotX_slice (s : State) : entrySlotX s = slice (activeStack s) 1424 48 := by
  unfold entrySlotX slice activeStack; congr 1; bv_omega

theorem entrySlotY_slice (s : State) : entrySlotY s = slice (activeStack s) 1472 48 := by
  unfold entrySlotY slice activeStack; congr 1; bv_omega

theorem entrySlotZ_slice (s : State) : entrySlotZ s = slice (activeStack s) 1520 48 := by
  unfold entrySlotZ slice activeStack; congr 1; bv_omega

theorem entrySlot_facts (s : State) (valid : (activeStack s).Valid) :
    (entrySlotX s).Valid ∧ (entrySlotY s).Valid ∧ (entrySlotZ s).Valid ∧
    (entrySlotX s).Disjoint (entrySlotY s) ∧ (entrySlotX s).Disjoint (entrySlotZ s) ∧
    (entrySlotY s).Disjoint (entrySlotZ s) := by
  rw [entrySlotX_slice, entrySlotY_slice, entrySlotZ_slice]
  refine ⟨slice_valid _ _ _ valid (by change _ ≤ 1856; decide) (by decide),
    slice_valid _ _ _ valid (by change _ ≤ 1856; decide) (by decide),
    slice_valid _ _ _ valid (by change _ ≤ 1856; decide) (by decide), ?_, ?_, ?_⟩
  all_goals exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1856; decide) (by decide) (by decide)

theorem entrySlot_inside (s : State) (valid : (activeStack s).Valid) :
    (∀ p, (entrySlotX s).Contains p → (activeStack s).Contains p) ∧
    (∀ p, (entrySlotY s).Contains p → (activeStack s).Contains p) ∧
    (∀ p, (entrySlotZ s).Contains p → (activeStack s).Contains p) := by
  rw [entrySlotX_slice, entrySlotY_slice, entrySlotZ_slice]
  exact ⟨slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide),
    slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide),
    slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide)⟩

#print axioms entrySlot_facts
#print axioms entrySlot_inside
end Crypto.BlsG1Mul.ARM64.Standard
