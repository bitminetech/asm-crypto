import Proofs.BlsAggregateKeys.RISCVCalls
import Proofs.BlsAggregateKeys.Stack
import Proofs.BlsAggregateKeys.KeyList

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,496,2768,112⟩
def listBase (s : CPU) : Address := s.reg 10#5
def output (s : CPU) : Region := ⟨s.reg 11#5,144⟩
def oneLiteral (base : Address) : Region := ⟨base + 24208#64,48⟩
def result (s : CPU) := (layoutAt s).result 240
def addStack (s : CPU) := (layoutAt s).part 1360 1408

theorem one_delta (base : Address) :
    (oneLiteral base).base = base + BitVec.ofInt 64 Image.riscvOneDelta := rfl

theorem stack_good (s : CPU) (space : 3264 ≤ (s.reg 2#5).toNat) : (layoutAt s).Good :=
  ⟨space,by change 384 + 112 ≤ 496; decide⟩

theorem add_area (s : CPU) :
    addStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1408 := by
  unfold addStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

end Crypto.BlsAggregateKeys.RISCV64
