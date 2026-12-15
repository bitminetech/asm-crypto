import Proofs.BlsSkToPk.X86Calls
import Proofs.BlsSkToPk.Stack

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsSkToPk.X86_64
open Crypto.Baseline (Address Region)
open X86

def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,376,1888,48⟩
def input (s : Cpu) : Region := ⟨s.regs.get .rdi,32⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rsi,48⟩
def generatorXY (base : Address) : Region := ⟨base + 39320#64,96⟩
def oneLiteral (base : Address) : Region := ⟨base + 38888#64,48⟩
def compressStack (s : Cpu) := (layoutAt s).part 496 1392

theorem stack_good (s : Cpu) (space : 2264 ≤ (s.regs.get .rsp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 320 + 48 ≤ 376; decide⟩

theorem compress_area (s : Cpu) :
    compressStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1392 := by
  unfold compressStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

end Crypto.BlsSkToPk.X86_64
