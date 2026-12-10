import Proofs.BlsG1Mul.ARMStandardWorkspace

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def outerStack (s : State) : Region := ⟨s.sp-1952#64,1952⟩
def callerSaved (s : State) : Region := ⟨s.sp-96#64,96⟩

theorem captured_active_slice (initial current : State) (stack : current.sp = initial.sp-528#64) :
    activeStack current = slice (outerStack initial) 0 1856 := by
  unfold activeStack slice outerStack
  rw [stack]; congr 1 <;> bv_omega

theorem caller_saved_slice (s : State) : callerSaved s = slice (outerStack s) 1856 96 := by
  unfold callerSaved slice outerStack; congr 1 <;> bv_omega

theorem active_saved_disjoint (initial current : State) (stack : current.sp = initial.sp-528#64)
    (valid : (outerStack initial).Valid) : (activeStack current).Disjoint (callerSaved initial) := by
  rw [captured_active_slice initial current stack, caller_saved_slice]
  exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1952; decide) (by decide) (by decide)

theorem saved_valid (s : State) (valid : (outerStack s).Valid) : (callerSaved s).Valid := by
  rw [caller_saved_slice]
  exact slice_valid _ _ _ valid (by change _ ≤ 1952; decide) (by decide)

theorem saved_inside (s : State) (valid : (outerStack s).Valid) :
    ∀ p, (callerSaved s).Contains p → (outerStack s).Contains p := by
  rw [caller_saved_slice]
  exact slice_inside _ _ _ valid (by change _ ≤ 1952; decide) (by decide)

#print axioms active_saved_disjoint
end Crypto.BlsG1Mul.ARM64.Standard
