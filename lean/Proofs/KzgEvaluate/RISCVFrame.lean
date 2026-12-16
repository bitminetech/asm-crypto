import Proofs.KzgEvaluate.RISCVOperations
import Proofs.KzgBatchInverse.Stack
import Proofs.KzgEvaluate.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,208,592,112⟩
def request (s : CPU) : Request := ⟨s.reg 10#5,s.reg 11#5,s.reg 12#5,s.reg 13#5⟩

theorem stack_good (s : CPU) (space : 800 ≤ (s.reg 2#5).toNat) : (layoutAt s).Good :=
  ⟨space,by change 64 + 112 ≤ 208; decide⟩

end Crypto.Kzg.Evaluate.RISCV64
