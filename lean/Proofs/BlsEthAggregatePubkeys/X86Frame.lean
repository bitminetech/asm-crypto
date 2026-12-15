import Proofs.BlsEthAggregatePubkeys.X86Calls
import Proofs.BlsEthAggregatePubkeys.Stack

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsEthAggregatePubkeys.X86_64
open Crypto.Baseline (Address Region)
open X86

def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,200,3008,48⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rsi,48⟩
def compressStack (s : Cpu) := (layoutAt s).part 1616 1392

theorem stack_good (s : Cpu) (space : 3208 ≤ (s.regs.get .rsp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 144 + 48 ≤ 200; decide⟩

theorem compress_area (s : Cpu) :
    compressStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1392 := by
  unfold compressStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

def linkSlot (s : Cpu) := (layoutAt s).part 3000 8

theorem link_eq (s : Cpu) : linkSlot s = ⟨(layoutAt s).low - 8#64,8⟩ := by
  unfold linkSlot Stack.part Stack.area Stack.bytes Stack.low Crypto.HMACSHA256.stackRegion
    Crypto.HMACSHA256.regionSlice layoutAt
  congr 1
  bv_omega

end Crypto.BlsEthAggregatePubkeys.X86_64
