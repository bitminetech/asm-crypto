import Proofs.KzgBatchInverse.X86Code
import Proofs.X86_64.Memory
import Proofs.KzgBatchInverse.Stack
import Proofs.KzgBatchInverse.Request

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline (Address Region)
open X86

open Crypto.Kzg.BatchInverse (Stack)

def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,120,208,48⟩
def args (s : Cpu) : Args := ⟨s.regs.get .rdi,s.regs.get .rsi,s.regs.get .rdx⟩
def request (s : Cpu) := Request.read (Crypto.X86_64.byteView s.mem) (args s)

theorem stack_good (s : Cpu) (space : 328 ≤ (s.regs.get .rsp).toNat) : (layoutAt s).Good :=
  ⟨space,by change 64 + 48 ≤ 120; decide⟩

open Crypto.Kzg.BatchInverse.Stack
def linkSlot (s : Cpu) := (layoutAt s).part 200 8

theorem link_eq (s : Cpu) : linkSlot s = ⟨(layoutAt s).low - 8#64,8⟩ := by
  unfold linkSlot Stack.part Stack.area Stack.bytes Stack.low Crypto.HMACSHA256.stackRegion
    Crypto.HMACSHA256.regionSlice layoutAt
  congr 1
  bv_omega

end Crypto.Kzg.BatchInverse.X86_64
