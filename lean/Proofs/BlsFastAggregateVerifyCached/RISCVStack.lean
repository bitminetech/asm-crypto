import Proofs.BlsCoreVerifyPoint.RISCVFlow

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.BlsMillerLoop (Stack)

def stack (s : Crypto.RISCV64.CPU) : Stack := ⟨s.reg 2#5,400,0,4080⟩

theorem point_depth (s t : Crypto.RISCV64.CPU) :
    (stack s).depth = (BlsCoreVerifyPoint.RISCV64.Stages.stack t).size := rfl

theorem stack_bytes (s : Crypto.RISCV64.CPU) :
    (stack s).size = 4480 := rfl

#print axioms point_depth
#print axioms stack_bytes

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
