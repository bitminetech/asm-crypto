import Proofs.BlsKeyCacheFill.RISCVCalls
import Proofs.BlsEthAggregatePubkeys.Stack
import Proofs.BlsKeyCacheFill.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

open Crypto.BlsEthAggregatePubkeys (Stack)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,256,2768,112⟩
def args (s : CPU) : Args := ⟨s.reg 10#5,s.reg 11#5,s.reg 12#5,s.reg 13#5⟩
def request (s : CPU) := Request.read s.mem (args s)

theorem stack_good (s : CPU) (space : 3024 ≤ (s.reg 2#5).toNat) : (layoutAt s).Good :=
  ⟨space,by change 144 + 112 ≤ 256; decide⟩

end Crypto.BlsKeyCacheFill.RISCV64
