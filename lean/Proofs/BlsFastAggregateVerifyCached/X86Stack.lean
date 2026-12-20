import Proofs.BlsCoreVerifyPoint.X86Flow

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.BlsMillerLoop (Stack)

def stack (s : X86.Cpu) : Stack := ⟨s.regs.get .rsp,376,8,3768⟩

theorem point_depth (s t : X86.Cpu) :
    (stack s).depth = (BlsCoreVerifyPoint.X86_64.Stages.stack t).size := rfl

theorem stack_bytes (s : X86.Cpu) :
    (stack s).size + 8 = 4160 := rfl

#print axioms point_depth
#print axioms stack_bytes

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
