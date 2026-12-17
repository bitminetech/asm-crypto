import Proofs.KzgProofImpl.X86Operations
import Proofs.X86_64.Memory
import Proofs.KzgG1Lincomb.Layout
import Proofs.KzgProofImpl.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline (Address Region)
open X86

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,56,1488,48⟩
def request (s : Cpu) : Request := ⟨s.regs.get .rdi,s.regs.get .rsi,s.regs.get .rdx,s.regs.get .rcx,s.regs.get .r8,s.regs.get .r9⟩

theorem stack_good (s : Cpu) (space : 1544 ≤ (s.regs.get .rsp).toNat) : G1Lincomb.FrameFit (layoutAt s) :=
  ⟨space,by change 48 ≤ 56; decide⟩

open Crypto.Kzg.BatchInverse.Stack
def linkSlot (s : Cpu) := (layoutAt s).part 1480 8

theorem link_eq (s : Cpu) : linkSlot s = ⟨(layoutAt s).low - 8#64,8⟩ := by
  unfold linkSlot Stack.part Stack.area Stack.bytes Stack.low Crypto.HMACSHA256.stackRegion
    Crypto.HMACSHA256.regionSlice layoutAt
  congr 1
  bv_omega

end Crypto.Kzg.ProofImpl.X86_64
