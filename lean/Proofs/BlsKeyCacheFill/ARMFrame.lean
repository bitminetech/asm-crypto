import Proofs.BlsKeyCacheFill.ARMCalls
import Proofs.BlsEthAggregatePubkeys.Stack
import Proofs.BlsKeyCacheFill.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

open Crypto.BlsEthAggregatePubkeys (Stack)

def layoutAt (s : State) : Stack := ⟨s.sp,240,2640,96⟩
def args (s : State) : Args := ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2,s.readReg64 .x3⟩
def request (s : State) := Request.read s.mem (args s)

theorem stack_good (s : State) (space : 2880 ≤ (s.sp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 144 + 96 ≤ 240; decide⟩

end Crypto.BlsKeyCacheFill.ARM64
