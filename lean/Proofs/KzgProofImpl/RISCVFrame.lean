import Proofs.KzgProofImpl.RISCVOperations
import Proofs.KzgG1Lincomb.Layout
import Proofs.KzgProofImpl.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,112,1616,112⟩
def request (s : CPU) : Request := ⟨s.reg 10#5,s.reg 11#5,s.reg 12#5,s.reg 13#5,s.reg 14#5,s.reg 15#5⟩

theorem stack_good (s : CPU) (space : 1728 ≤ (s.reg 2#5).toNat) : G1Lincomb.FrameFit (layoutAt s) :=
  ⟨space,by change 112 ≤ 112; decide⟩

end Crypto.Kzg.ProofImpl.RISCV64
