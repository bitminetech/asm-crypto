import Proofs.BlsG1Mul.X86StandardAmbient
import Proofs.BlsAggregate.X86Code
import Proofs.BlsAggregate.Stack
import Proofs.BlsAggregate.SignatureList

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsAggregate.X86_64
open Crypto.Baseline (Address Region)
open X86

def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,920,2464,48⟩
def listBase (s : Cpu) : Address := s.regs.get .rdi
def output (s : Cpu) : Region := ⟨s.regs.get .rsi,96⟩
def oneLiteral (base : Address) : Region := ⟨base + 37832#64,48⟩
def result (s : Cpu) := (layoutAt s).result 576
def addStack (s : Cpu) := (layoutAt s).part 480 1984

theorem one_delta (base : Address) :
    (oneLiteral base).base = base + BitVec.ofInt 64 Image.x86OneDelta := rfl

theorem stack_good (s : Cpu) (space : 3384 ≤ (s.regs.get .rsp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 864 + 48 ≤ 920; decide⟩

theorem add_area (s : Cpu) :
    addStack s = Crypto.HMACSHA256.stackRegion (layoutAt s).low 1984 := by
  unfold addStack layoutAt Stack.part Stack.area Stack.bytes Stack.low
    Crypto.HMACSHA256.regionSlice Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

#print axioms one_delta
#print axioms stack_good
#print axioms add_area

end Crypto.BlsAggregate.X86_64
