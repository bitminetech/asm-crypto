import Proofs.KzgProofImpl.ARMOperations
import Proofs.KzgG1Lincomb.Layout
import Proofs.KzgProofImpl.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : State) : Stack := ⟨s.sp,96,1520,96⟩
def request (s : State) : Request := ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2,s.readReg64 .x3,s.readReg64 .x4,s.readReg64 .x5⟩

theorem stack_good (s : State) (space : 1616 ≤ (s.sp).toNat) : G1Lincomb.FrameFit (layoutAt s) :=
  ⟨space,by change 96 ≤ 96; decide⟩

end Crypto.Kzg.ProofImpl.ARM64
