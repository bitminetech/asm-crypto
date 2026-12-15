import Proofs.BlsSkToPk.RISCVCalls
import Proofs.BlsSkToPk.Stack

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,432,2048,112⟩
def input (s : CPU) : Region := ⟨s.reg 10#5,32⟩
def output (s : CPU) : Region := ⟨s.reg 11#5,48⟩
def generatorXY (base : Address) : Region := ⟨base + 25648#64,96⟩
def oneLiteral (base : Address) : Region := ⟨base + 25216#64,48⟩
def compressStack (s : CPU) := (layoutAt s).part 448 1600

theorem stack_good (s : CPU) (space : 2480 ≤ (s.reg 2#5).toNat) : (layoutAt s).Good :=
  ⟨space,by change 320 + 112 ≤ 432; decide⟩

theorem compress_area (s : CPU) :
    compressStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1600 := by
  unfold compressStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

end Crypto.BlsSkToPk.RISCV64
