import Proofs.BlsG1Add.ARMResources
import Proofs.BlsG1Mul.ARMDoubleView
import Proofs.BlsFp12Conjugate.RegionSlice

set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def activeStack (s : State) : Region := ⟨s.sp-1424#64,1712⟩

def accRegion (s : State) : Region := pointRegion s.sp
def savedRegion (s : State) : Region := pointRegion (s.sp+144#64)

theorem acc_slice (s : State) : accRegion s = slice (activeStack s) 1424 144 := by
  unfold accRegion pointRegion slice activeStack
  congr 1
  bv_omega

theorem saved_slice (s : State) : savedRegion s = slice (activeStack s) 1568 144 := by
  unfold savedRegion pointRegion slice activeStack
  congr 1
  bv_omega

theorem child_double_stack (s : State) :
    BlsG1Double.ARM64.stackRegion s = slice (activeStack s) 816 608 := by
  unfold BlsG1Double.ARM64.stackRegion slice activeStack
  congr 1
  bv_omega

theorem child_add_stack (s : State) :
    BlsG1Add.ARM64.stackRegion s = slice (activeStack s) 0 1424 := by
  unfold BlsG1Add.ARM64.stackRegion slice activeStack
  congr 1
  bv_omega

theorem scalar_child_slots (s : State) (valid : (activeStack s).Valid) :
    (accRegion s).Valid ∧ (savedRegion s).Valid ∧
    (BlsG1Double.ARM64.stackRegion s).Disjoint (accRegion s) ∧
    (BlsG1Double.ARM64.stackRegion s).Disjoint (savedRegion s) ∧
    (BlsG1Add.ARM64.stackRegion s).Disjoint (accRegion s) ∧
    (BlsG1Add.ARM64.stackRegion s).Disjoint (savedRegion s) := by
  rw [acc_slice,saved_slice,child_double_stack,child_add_stack]
  have extent : (activeStack s).bytes = 1712 := rfl
  refine ⟨slice_valid _ _ _ valid (by rw [extent] <;> decide) (by decide), slice_valid _ _ _ valid (by rw [extent] <;> decide) (by decide),
    ?_,?_,?_,?_⟩
  all_goals exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1712; decide) (by decide) (by decide)

#print axioms scalar_child_slots
end Crypto.BlsG1Mul.ARM64
