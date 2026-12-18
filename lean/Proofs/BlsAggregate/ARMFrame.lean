import Proofs.BlsAggregate.ARMCode
import Proofs.BlsAggregate.Stack
import Proofs.BlsAggregate.SignatureList

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsAggregate.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

def layoutAt (s : State) : Stack := ⟨s.sp,960,2592,96⟩
def listBase (s : State) : Address := s.readReg64 .x0
def output (s : State) : Region := ⟨s.readReg64 .x1,96⟩
def oneLiteral (base : Address) : Region := ⟨base + 30864#64,48⟩
def result (s : State) := (layoutAt s).result 576
def addStack (s : State) := (layoutAt s).part 544 2048

theorem one_delta (base : Address) :
    (oneLiteral base).base = base + BitVec.ofInt 64 Image.arm64OneDelta := rfl

theorem stack_good (s : State) (space : 3552 ≤ (s.sp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 864 + 96 ≤ 960; decide⟩

theorem add_area (s : State) :
    addStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 2048 := by
  unfold addStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

#print axioms one_delta
#print axioms stack_good
#print axioms add_area

end Crypto.BlsAggregate.ARM64
