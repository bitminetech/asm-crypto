import Proofs.BlsAggregate.RISCVCode
import Proofs.BlsAggregate.Stack
import Proofs.BlsAggregate.SignatureList

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsAggregate.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,976,2624,112⟩
def listBase (s : CPU) : Address := s.reg 10#5
def output (s : CPU) : Region := ⟨s.reg 11#5,96⟩
def oneLiteral (base : Address) : Region := ⟨base + 24608#64,48⟩
def result (s : CPU) := (layoutAt s).result 576
def addStack (s : CPU) := (layoutAt s).part 560 2064

theorem one_delta (base : Address) :
    (oneLiteral base).base = base + BitVec.ofInt 64 Image.riscvOneDelta := rfl

theorem stack_good (s : CPU) (space : 3600 ≤ (s.reg 2#5).toNat) : (layoutAt s).Good :=
  ⟨space,by change 864 + 112 ≤ 976; decide⟩

theorem add_area (s : CPU) :
    addStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 2064 := by
  unfold addStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

#print axioms one_delta
#print axioms stack_good
#print axioms add_area

end Crypto.BlsAggregate.RISCV64
