import Proofs.BlsAggregateKeys.ARMCalls
import Proofs.BlsAggregateKeys.Stack
import Proofs.BlsAggregateKeys.KeyList

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsAggregateKeys.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

def layoutAt (s : State) : Stack := ⟨s.sp,528,2640,96⟩
def listBase (s : State) : Address := s.readReg64 .x0
def output (s : State) : Region := ⟨s.readReg64 .x1,144⟩
def oneLiteral (base : Address) : Region := ⟨base + 30512#64,48⟩
def result (s : State) := (layoutAt s).result 288
def addStack (s : State) := (layoutAt s).part 1312 1328

theorem one_delta (base : Address) :
    (oneLiteral base).base = base + BitVec.ofInt 64 Image.arm64OneDelta := rfl

theorem stack_good (s : State) (space : 3168 ≤ (s.sp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 384 + 96 ≤ 528; decide⟩

theorem add_area (s : State) :
    addStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1328 := by
  unfold addStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

end Crypto.BlsAggregateKeys.ARM64
