import Proofs.BlsAggregateKeys.X86Calls
import Proofs.BlsAggregateKeys.Stack
import Proofs.BlsAggregateKeys.KeyList

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsAggregateKeys.X86_64
open Crypto.Baseline (Address Region)
open X86

def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,488,2512,48⟩
def listBase (s : Cpu) : Address := s.regs.get .rdi
def output (s : Cpu) : Region := ⟨s.regs.get .rsi,144⟩
def oneLiteral (base : Address) : Region := ⟨base + 37352#64,48⟩
def result (s : Cpu) := (layoutAt s).result 288
def addStack (s : Cpu) := (layoutAt s).part 1216 1296

theorem one_delta (base : Address) :
    (oneLiteral base).base = base + BitVec.ofInt 64 Image.x86OneDelta := rfl

theorem stack_good (s : Cpu) (space : 3000 ≤ (s.regs.get .rsp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 384 + 48 ≤ 488; decide⟩

theorem add_area (s : Cpu) :
    addStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1296 := by
  unfold addStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

end Crypto.BlsAggregateKeys.X86_64
