import Proofs.BlsG1Double.ARMStandardResources
import Proofs.BlsG1Mul.ARMStandardCalls
import Proofs.BlsG1Mul.ARMWorkspace
import Proofs.BlsG1Add.ARMStandardResources

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slices_disjoint)

def activeStack (s : State) : Region := ⟨s.sp-1424#64,1856⟩
def accRegion (s : State) : Region := pointRegion s.sp
def selectedRegion (s : State) : Region := pointRegion (s.sp+144#64)
def tempRegion (s : State) : Region := pointRegion (s.sp+288#64)

theorem acc_slice (s : State) : accRegion s = slice (activeStack s) 1424 144 := by
  unfold accRegion pointRegion slice activeStack; congr 1; bv_omega

theorem selected_slice (s : State) : selectedRegion s = slice (activeStack s) 1568 144 := by
  unfold selectedRegion pointRegion slice activeStack; congr 1; bv_omega

theorem temp_slice (s : State) : tempRegion s = slice (activeStack s) 1712 144 := by
  unfold tempRegion pointRegion slice activeStack; congr 1; bv_omega

theorem double_stack_slice (s : State) :
    BlsG1Double.Standard.ARM64.stackRegion s = slice (activeStack s) 816 608 := by
  unfold BlsG1Double.Standard.ARM64.stackRegion slice activeStack; congr 1; bv_omega

theorem add_stack_slice (s : State) :
    BlsG1Add.Standard.ARM64.stackRegion s = slice (activeStack s) 0 1424 := by
  unfold BlsG1Add.Standard.ARM64.stackRegion slice activeStack; congr 1; bv_omega

theorem workspace_regions (s : State) (valid : (activeStack s).Valid) :
    (accRegion s).Valid ∧ (selectedRegion s).Valid ∧ (tempRegion s).Valid ∧
    (accRegion s).Disjoint (selectedRegion s) ∧ (accRegion s).Disjoint (tempRegion s) ∧
    (selectedRegion s).Disjoint (tempRegion s) ∧
    (BlsG1Double.Standard.ARM64.stackRegion s).Disjoint (accRegion s) ∧
    (BlsG1Double.Standard.ARM64.stackRegion s).Disjoint (selectedRegion s) ∧
    (BlsG1Double.Standard.ARM64.stackRegion s).Disjoint (tempRegion s) ∧
    (BlsG1Add.Standard.ARM64.stackRegion s).Disjoint (accRegion s) ∧
    (BlsG1Add.Standard.ARM64.stackRegion s).Disjoint (selectedRegion s) ∧
    (BlsG1Add.Standard.ARM64.stackRegion s).Disjoint (tempRegion s) := by
  rw [acc_slice, selected_slice, temp_slice, double_stack_slice, add_stack_slice]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact slice_valid _ _ _ valid (by change _ ≤ 1856; decide) (by decide)
    | exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1856; decide) (by decide) (by decide)

#print axioms workspace_regions
end Crypto.BlsG1Mul.ARM64.Standard
