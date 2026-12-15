import Proofs.BlsEthAggregatePubkeys.RISCVCalls
import Proofs.BlsEthAggregatePubkeys.Stack

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsEthAggregatePubkeys.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)

def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,256,3264,112⟩
def output (s : CPU) : Region := ⟨s.reg 11#5,48⟩
def aggregateBase (base : Address) := Child.aggregate.receiver base
def compressBase (base : Address) := Child.compress.receiver base
def compressStack (s : CPU) := (layoutAt s).part 1664 1600

theorem stack_good (s : CPU) (space : 3520 ≤ (s.reg 2#5).toNat) : (layoutAt s).Good :=
  ⟨space,by change 144 + 112 ≤ 256; decide⟩

theorem compress_area (s : CPU) :
    compressStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1600 := by
  unfold compressStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

end Crypto.BlsEthAggregatePubkeys.RISCV64
