import Proofs.BlsSkToPk.ARMCalls
import Proofs.BlsSkToPk.Stack

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsSkToPk.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

def layoutAt (s : State) : Stack := ⟨s.sp,416,1952,96⟩
def input (s : State) : Region := ⟨s.readReg64 .x0,32⟩
def output (s : State) : Region := ⟨s.readReg64 .x1,48⟩
def generatorXY (base : Address) : Region := ⟨base + 32128#64,96⟩
def oneLiteral (base : Address) : Region := ⟨base + 31696#64,48⟩
def compressStack (s : State) := (layoutAt s).part 464 1488

theorem stack_good (s : State) (space : 2368 ≤ (s.sp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 320 + 96 ≤ 416; decide⟩

theorem compress_area (s : State) :
    compressStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1488 := by
  unfold compressStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

end Crypto.BlsSkToPk.ARM64
