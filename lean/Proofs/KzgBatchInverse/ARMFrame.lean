import Proofs.KzgBatchInverse.ARMCode
import Proofs.KzgBatchInverse.Stack
import Proofs.KzgBatchInverse.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : State) : Stack := ⟨s.sp,160,192,96⟩
def args (s : State) : Args := ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2⟩
def request (s : State) := Request.read s.mem (args s)

theorem stack_good (s : State) (space : 352 ≤ (s.sp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 64 + 96 ≤ 160; decide⟩

end Crypto.Kzg.BatchInverse.ARM64
