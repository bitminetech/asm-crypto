import Proofs.KzgBatchInverse.X86Composite
import Proofs.KzgBatchInverse.X86InverseCall
import Proofs.KzgBatchInverse.X86MulCall

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

structure ChildReturn (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  dest : t.regs.get .rbx = s.regs.get .rbx
  source : t.regs.get .rbp = s.regs.get .rbp
  count : t.regs.get .r12 = s.regs.get .r12
  index : t.regs.get .r13 = s.regs.get .r13
  input : t.regs.get .r14 = s.regs.get .r14
  output : t.regs.get .r15 = s.regs.get .r15

namespace Multiply
open Crypto.Kzg.FrMul.X86_64

theorem returned {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (execute program c.cpu) := by
  have h := native_result c.cpu base c.inputs c.stackExtent c.resultExtent c.stackResult c.returnCanonical
  exact ⟨h.returns,h.stack,h.live,h.rbx,h.rbp,h.r12,h.r13,h.r14,h.r15⟩

end Multiply

namespace Inversion
open Crypto.Kzg.FrPow.X86_64

theorem returned {base : Address} (c : Call base) :
    ChildReturn c.cpu (result c) := by
  have h := c.child.finish_result
  refine ⟨h.pc.trans ?_,h.stack.trans ?_,h.live,(h.saved 0).trans ?_,(h.saved 1).trans ?_,(h.saved 2).trans ?_,(h.saved 3).trans ?_,(h.saved 4).trans ?_,(h.saved 5).trans ?_⟩
  all_goals rw [c.childCPU];rfl

end Inversion
end Crypto.Kzg.BatchInverse.X86_64
