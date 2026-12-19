import Proofs.BlsPairingCheck.ARMPorts
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.ARMCarry
import Proofs.BlsFp12MulStandard.ARMPaired

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within record)
open Crypto.BlsMillerLoop.ARM64 (Returned)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFp12Mul (values element)

variable {s t : Arm64.State} {l : Layout} {base : Word} {st : Stack}

theorem returned_mul {c : BlsFp12MulStandard.ARM64.Invocation base} (h : BlsFp12MulStandard.ARM64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.abi.x18_to_x30 19 (by decide),h.abi.x18_to_x30 22 (by decide),h.abi.x18_to_x30 25 (by decide),
    h.abi.x18_to_x30 20 (by decide),h.abi.x18_to_x30 21 (by decide),h.abi.x18_to_x30 23 (by decide),
    h.abi.x18_to_x30 24 (by decide),h.abi.x18_to_x30 26 (by decide),h.abi.x18_to_x30 18 (by decide),
    h.abi.x18_to_x30 27 (by decide),h.abi.x18_to_x30 28 (by decide),h.abi.x18_to_x30 29 (by decide),
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩,
    h.returns,h.abi.stack,h.live⟩

theorem MulArgs.areas (h : MulArgs l s) :
    ((BlsFp12MulStandard.ARM64.layout s).region .input) = record l.work ∧
    ((BlsFp12MulStandard.ARM64.layout s).region .other) = record l.queue ∧
    ((BlsFp12MulStandard.ARM64.layout s).region .result) = record l.temp := by
  change record (s.readReg64 .x0) = _ ∧ record (s.readReg64 .x1) = _ ∧ record (s.readReg64 .x2) = _
  rw [h.left,h.right,h.output]
  exact ⟨rfl,rfl,rfl⟩

theorem MulArgs.value {call : BlsFp12MulStandard.ARM64.Invocation base}
    (h : MulArgs l call.cpu) (r : BlsFp12MulStandard.ARM64.SerialResult call t) :
    values (memory t) l.temp = BlsFp12Mul.reference
      (element (memory call.cpu) l.work) (element (memory call.cpu) l.queue) := by
  rw [← h.output,← h.left,← h.right]
  exact r.value

theorem MulArgs.effect {call : BlsFp12MulStandard.ARM64.Invocation base}
    (h : MulArgs l call.cpu) (top : call.cpu.sp = st.child)
    (r : BlsFp12MulStandard.ARM64.SerialResult call t) :
    Effect (record l.temp) (stackRegion st.child 2992) (memory call.cpu) (memory t) := by
  rw [← h.areas.2.2,← top,← mul_stack]
  intro q outside frame
  exact r.outside q outside frame

theorem MulArgs.impact {call : BlsFp12MulStandard.ARM64.Invocation base}
    (h : MulArgs l call.cpu) (frame : Frame l st.full) (fits : st.fits) (room : 2992 ≤ st.depth)
    (top : call.cpu.sp = st.child)
    (r : BlsFp12MulStandard.ARM64.SerialResult call t) : Impact l st (memory call.cpu) (memory t) :=
  (h.effect top r).impact frame fits room frame.temp_in

#print axioms returned_mul
#print axioms MulArgs.areas
#print axioms MulArgs.value
#print axioms MulArgs.effect
#print axioms MulArgs.impact

end Crypto.BlsPairingCheck.ARM64
