import Proofs.KzgQuotientInDomain.ARMOperations
import Proofs.KzgBatchInverse.Stack
import Proofs.KzgQuotientInDomain.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : State) : Stack := ⟨s.sp,160,464,96⟩
def request (s : State) : Request := ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2,s.readReg64 .x3,s.readReg64 .x4⟩

theorem stack_good (s : State) (space : 624 ≤ (s.sp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 64 + 96 ≤ 160; decide⟩

end Crypto.Kzg.QuotientInDomain.ARM64
