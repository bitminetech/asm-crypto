import Proofs.BlsPairingCheck.X86Ports
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.X86Carry
import Proofs.BlsFp12MulStandard.X86Paired

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within record)
open Crypto.BlsMillerLoop.X86_64 (Returned)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFp12Mul (values element)

variable {s t : X86.Cpu} {l : Layout} {base : Word} {st : Stack}

theorem returned_mul [BlsFp12MulStandard.X86_64.FeatureProfile] {c : BlsFp12MulStandard.X86_64.Invocation base} (h : BlsFp12MulStandard.X86_64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.returns,h.stack,h.live⟩

theorem MulArgs.areas (h : MulArgs l s) :
    BlsFp12MulStandard.X86_64.inputArea s = record l.work ∧
    BlsFp12MulStandard.X86_64.otherArea s = record l.queue ∧
    BlsFp12MulStandard.X86_64.outputArea s = record l.temp := by
  change record (s.regs.get .rdi) = _ ∧ record (s.regs.get .rsi) = _ ∧ record (s.regs.get .rdx) = _
  rw [h.left,h.right,h.output]
  exact ⟨rfl,rfl,rfl⟩

theorem MulArgs.value [BlsFp12MulStandard.X86_64.FeatureProfile] {call : BlsFp12MulStandard.X86_64.Invocation base}
    (h : MulArgs l call.cpu) (r : BlsFp12MulStandard.X86_64.SerialResult call t) :
    values (memory t) l.temp = BlsFp12Mul.reference
      (element (memory call.cpu) l.work) (element (memory call.cpu) l.queue) := by
  rw [← h.output,← h.left,← h.right]
  exact r.value

theorem MulArgs.effect [BlsFp12MulStandard.X86_64.FeatureProfile] {call : BlsFp12MulStandard.X86_64.Invocation base}
    (h : MulArgs l call.cpu) (top : call.cpu.regs.get .rsp = st.child)
    (r : BlsFp12MulStandard.X86_64.SerialResult call t) :
    Effect (record l.temp) (stackRegion st.child 2920) (memory call.cpu) (memory t) := by
  rw [← h.areas.2.2,← top,← mul_stack]
  intro q outside frame
  exact congrArg (fun v => some (none, v)) (r.frame q frame outside)

theorem MulArgs.impact [BlsFp12MulStandard.X86_64.FeatureProfile] {call : BlsFp12MulStandard.X86_64.Invocation base}
    (h : MulArgs l call.cpu) (frame : Frame l st.full) (fits : st.fits) (room : 2920 ≤ st.depth)
    (top : call.cpu.regs.get .rsp = st.child)
    (r : BlsFp12MulStandard.X86_64.SerialResult call t) : Impact l st (memory call.cpu) (memory t) :=
  (h.effect top r).impact frame fits room frame.temp_in

#print axioms returned_mul
#print axioms MulArgs.areas
#print axioms MulArgs.value
#print axioms MulArgs.effect
#print axioms MulArgs.impact

end Crypto.BlsPairingCheck.X86_64
