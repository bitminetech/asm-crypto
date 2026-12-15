import Proofs.BlsEthAggregatePubkeys.ARMCalls
import Proofs.BlsEthAggregatePubkeys.Stack

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsEthAggregatePubkeys.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

def layoutAt (s : State) : Stack := ⟨s.sp,240,3168,96⟩
def listBase (s : State) := s.readReg64 .x0
def header (s : State) := BlsAggregateKeys.Header.read s.mem (listBase s)
def list (s : State) := (header s).keys s.mem
def output (s : State) : Region := ⟨s.readReg64 .x1,48⟩
def compressStack (s : State) := (layoutAt s).part 1680 1488

theorem stack_good (s : State) (space : 3408 ≤ (s.sp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 144 + 96 ≤ 240; decide⟩

theorem compress_area (s : State) :
    compressStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1488 := by
  unfold compressStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

end Crypto.BlsEthAggregatePubkeys.ARM64
