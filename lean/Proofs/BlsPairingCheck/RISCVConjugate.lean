import Proofs.BlsPairingCheck.RISCVPorts
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.RISCVCarry
import Proofs.BlsFp12Conjugate.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.RISCV64 (Returned)
open Crypto.BlsFp12Conjugate (Limbs conjugated_value)
open Crypto.BlsFp12Mul (values element)
open Crypto.BlsFp12Conjugate.RISCV64 (scopeAt input output AmbientInvocation)

theorem ConjArgs.outcome {base : Word} {l : Layout} {c : AmbientInvocation base}
    (a : ConjArgs l c.cpu) {t : Crypto.RISCV64.CPU}
    (h : BlsFp12Conjugate.RISCV64.Result c t)
    (frame : ∀ p, ¬(scopeAt c.cpu).exclusive p → t.mem.cells p = c.cpu.mem.cells p) :
    Returned c.cpu t ∧
    values (memory t) l.queue = BlsFp12Conjugate.ethlibReference (element (memory c.cpu) l.temp) ∧
    Effect l.conjugate (BlsFp12Conjugate.RISCV64.stack c.cpu) (memory c.cpu) (memory t) := by
  have left : BlsFp12Conjugate.RISCV64.input c.cpu = l.temp := a.input
  have right : BlsFp12Conjugate.RISCV64.output c.cpu = l.queue := a.output
  refine ⟨⟨⟨h.saved 2,h.saved 5,h.saved 8,
    h.saved 3,h.saved 4,h.saved 6,h.saved 7,h.saved 9,h.saved 10,
    h.fixed 3 (by decide),h.fixed 4 (by decide),h.saved 1,h.saved 11,h.saved 12⟩,h.returns,h.stack⟩,?_,?_⟩
  · have value := h.fieldValue
    rw [left,right] at value
    exact value
  · intro addr away outside
    apply frame
    rintro (w|stk)
    · change (BlsFp12Mul.whole (BlsFp12Conjugate.RISCV64.output c.cpu)).Contains addr at w
      rw [right] at w
      exact away w
    · exact outside stk

#print axioms ConjArgs.outcome

end Crypto.BlsPairingCheck.RISCV64
