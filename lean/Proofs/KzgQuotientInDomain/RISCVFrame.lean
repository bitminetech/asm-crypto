import Proofs.KzgQuotientInDomain.RISCVOperations
import Proofs.KzgBatchInverse.Stack
import Proofs.KzgQuotientInDomain.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,176,592,112⟩
def request (s : CPU) : Request := ⟨s.reg 10#5,s.reg 11#5,s.reg 12#5,s.reg 13#5,s.reg 14#5⟩

theorem stack_good (s : CPU) (space : 768 ≤ (s.reg 2#5).toNat) : (layoutAt s).Good :=
  ⟨space,by change 64 + 112 ≤ 176; decide⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
