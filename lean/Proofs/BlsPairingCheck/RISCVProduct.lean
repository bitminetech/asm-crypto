import Proofs.BlsPairingCheck.RISCVPorts
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.RISCVCarry
import Proofs.BlsFp12MulStandard.RISCVPaired

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within record)
open Crypto.BlsMillerLoop.RISCV64 (Returned)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFp12Mul (values element)

variable {s t : Crypto.RISCV64.CPU} {l : Layout} {base : Word} {st : Stack}

theorem returned_mul {c : BlsFp12MulStandard.RISCV64.Invocation base} (h : BlsFp12MulStandard.RISCV64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.regs 9 (by decide),h.regs 20 (by decide),h.regs 23 (by decide),
    h.regs 18 (by decide),h.regs 19 (by decide),h.regs 21 (by decide),
    h.regs 22 (by decide),h.regs 24 (by decide),h.regs 25 (by decide),
    h.regs 3 (by decide),h.regs 4 (by decide),h.regs 8 (by decide),
    h.regs 26 (by decide),h.regs 27 (by decide)⟩,
    h.returns,h.stack⟩

theorem MulArgs.areas (h : MulArgs l s) :
    BlsFp12MulStandard.RISCV64.inputArea s = record l.work ∧
    BlsFp12MulStandard.RISCV64.otherArea s = record l.queue ∧
    BlsFp12MulStandard.RISCV64.outputArea s = record l.temp := by
  change record (s.reg 10) = _ ∧ record (s.reg 11) = _ ∧ record (s.reg 12) = _
  rw [h.left,h.right,h.output]
  exact ⟨rfl,rfl,rfl⟩

theorem MulArgs.value {call : BlsFp12MulStandard.RISCV64.Invocation base}
    (h : MulArgs l call.cpu) (r : BlsFp12MulStandard.RISCV64.SerialResult call t) :
    values (memory t) l.temp = BlsFp12Mul.reference
      (element (memory call.cpu) l.work) (element (memory call.cpu) l.queue) := by
  rw [← h.output,← h.left,← h.right]
  exact r.value

theorem MulArgs.effect {call : BlsFp12MulStandard.RISCV64.Invocation base}
    (h : MulArgs l call.cpu) (top : call.cpu.reg 2 = st.child)
    (r : BlsFp12MulStandard.RISCV64.SerialResult call t) :
    Effect (record l.temp) (stackRegion st.child 3104) (memory call.cpu) (memory t) := by
  rw [← h.areas.2.2,← top,← mul_stack]
  intro q outside frame
  exact r.frame q frame outside

theorem MulArgs.impact {call : BlsFp12MulStandard.RISCV64.Invocation base}
    (h : MulArgs l call.cpu) (frame : Frame l st.full) (fits : st.fits) (room : 3104 ≤ st.depth)
    (top : call.cpu.reg 2 = st.child)
    (r : BlsFp12MulStandard.RISCV64.SerialResult call t) : Impact l st (memory call.cpu) (memory t) :=
  (h.effect top r).impact frame fits room frame.temp_in

#print axioms returned_mul
#print axioms MulArgs.areas
#print axioms MulArgs.value
#print axioms MulArgs.effect
#print axioms MulArgs.impact

end Crypto.BlsPairingCheck.RISCV64
