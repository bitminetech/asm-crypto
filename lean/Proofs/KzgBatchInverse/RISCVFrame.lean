import Proofs.KzgBatchInverse.RISCVCode
import Proofs.KzgBatchInverse.Stack
import Proofs.KzgBatchInverse.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,176,288,112⟩
def args (s : CPU) : Args := ⟨s.reg 10#5,s.reg 11#5,s.reg 12#5⟩
def request (s : CPU) := Request.read s.mem (args s)

theorem stack_good (s : CPU) (space : 464 ≤ (s.reg 2#5).toNat) : (layoutAt s).Good :=
  ⟨space,by change 64 + 112 ≤ 176; decide⟩

end Crypto.Kzg.BatchInverse.RISCV64
