import Proofs.BlsCoreVerifyPoint.ARMFlow

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.BlsMillerLoop (Stack)

def stack (s : Arm64.State) : Stack := ⟨s.sp,384,0,3968⟩

theorem point_depth (s t : Arm64.State) :
    (stack s).depth = (BlsCoreVerifyPoint.ARM64.Stages.stack t).size := rfl

theorem stack_bytes (s : Arm64.State) :
    (stack s).size = 4352 := rfl

#print axioms point_depth
#print axioms stack_bytes

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
