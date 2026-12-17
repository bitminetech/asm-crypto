import Proofs.BlsG2Uncompress.ARMRun
import Proofs.BlsG2Uncompress.ARMDispatch

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)

def workingStack (s : State) : Address := s.sp - 496#64

def parserFrame (s : State) : Region := regionSlice (frame s) 1152 176
def sqrtFrame (s : State) : Region := regionSlice (frame s) 0 1328

theorem work_base (s : State) : (workArea s).base = workingStack s := by
  rw [workArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem x_base (s : State) : (xArea s).base = workingStack s := by
  rw [xArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem y_base (s : State) : (yArea s).base = workingStack s + 96#64 := by
  rw [yArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

theorem z_base (s : State) : (zArea s).base = workingStack s + 192#64 := by
  rw [zArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

theorem rhs_base (s : State) : (rhsArea s).base = workingStack s + 288#64 := by
  rw [rhsArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

theorem sign_base (s : State) : (signArea s).base = workingStack s + 384#64 := by
  rw [signArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

#print axioms work_base
#print axioms x_base
#print axioms y_base
#print axioms z_base
#print axioms rhs_base
#print axioms sign_base

end Crypto.BlsG2Uncompress.ARM64
