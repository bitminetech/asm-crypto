import Proofs.KzgBatchInverse.ARMComposite
import Proofs.KzgBatchInverse.ARMInverseCall
import Proofs.KzgBatchInverse.ARMMulCall

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

structure ChildReturn (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  dest : t.readReg64 .x19 = s.readReg64 .x19
  source : t.readReg64 .x20 = s.readReg64 .x20
  count : t.readReg64 .x21 = s.readReg64 .x21
  index : t.readReg64 .x22 = s.readReg64 .x22
  input : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x24 = s.readReg64 .x24

namespace Multiply
open Crypto.Kzg.FrMul.ARM64

theorem returned {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (execute c.cpu) := by
  obtain ⟨_,_,_,pc,live,_⟩ := serial_effect c.cpu (operands c)
  have saved : RegisterFrame nativeSaved c.cpu (execute c.cpu) :=
    decoded_register_frame nativeSaved code c.cpu (by decide +kernel)
  exact ⟨pc,stack_preserved _,live.trans c.live,
    saved.regs 19#5 (by decide),saved.regs 20#5 (by decide),saved.regs 21#5 (by decide),
    saved.regs 22#5 (by decide),saved.regs 23#5 (by decide),saved.regs 24#5 (by decide)⟩

end Multiply

namespace Inversion
open Crypto.Kzg.FrPow.ARM64

theorem returned {base : Address} (c : Call base) :
    ChildReturn c.cpu (result c) := by
  have h := c.child.execute
  have keep (i : Fin 12) := h.saved i
  refine ⟨h.pc.trans ?_,h.sp.trans ?_,h.running,(keep 2).trans ?_,(keep 3).trans ?_,(keep 4).trans ?_,(keep 5).trans ?_,(keep 6).trans ?_,(keep 7).trans ?_⟩
  all_goals rw [c.childCPU];rfl

end Inversion
end Crypto.Kzg.BatchInverse.ARM64
