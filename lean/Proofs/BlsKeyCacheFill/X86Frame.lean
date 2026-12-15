import Proofs.BlsKeyCacheFill.X86Calls
import Proofs.BlsEthAggregatePubkeys.Stack
import Proofs.BlsKeyCacheFill.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.BlsKeyCacheFill.X86_64
open Crypto.Baseline (Address Region)
open X86

open Crypto.BlsEthAggregatePubkeys (Stack)

def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,200,2512,48⟩
def args (s : Cpu) : Args := ⟨s.regs.get .rdi,s.regs.get .rsi,s.regs.get .rdx,s.regs.get .rcx⟩
def request (s : Cpu) := Request.read (Crypto.X86_64.byteView s.mem) (args s)

theorem stack_good (s : Cpu) (space : 2712 ≤ (s.regs.get .rsp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 144 + 48 ≤ 200; decide⟩

open Crypto.BlsEthAggregatePubkeys.Stack
def linkSlot (s : Cpu) := (layoutAt s).part 2504 8

theorem link_eq (s : Cpu) : linkSlot s = ⟨(layoutAt s).low - 8#64,8⟩ := by
  unfold linkSlot Stack.part Stack.area Stack.bytes Stack.low Crypto.HMACSHA256.stackRegion
    Crypto.HMACSHA256.regionSlice layoutAt
  congr 1
  bv_omega

end Crypto.BlsKeyCacheFill.X86_64
