import Proofs.BlsPairingCheck.X86Ports
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.X86Carry
import Proofs.BlsFp12Conjugate.X86Equal

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.X86_64 (Returned)
open Crypto.BlsFp12Conjugate (Limbs conjugated_value)
open Crypto.BlsFp12Mul (values element)
open Crypto.BlsFp12Conjugate.X86_64 (Invocation complete prepared_effect_of ready_callee after_neg
  serial_abi serial_words serial_outside input output native_path Trace Routes public_trace)

attribute [local irreducible] complete

theorem ConjArgs.outcome {base : Word} {l : Layout} {c : Invocation base}
    (a : ConjArgs l c.cpu) :
    Returned c.cpu (complete c.cpu) ∧
    values (memory (complete c.cpu)) l.queue = BlsFp12Conjugate.ethlibReference (element (memory c.cpu) l.temp) ∧
    Effect l.conjugate (BlsFp12Conjugate.X86_64.stack c.cpu) (memory c.cpu) (memory (complete c.cpu)) := by
  have left : BlsFp12Conjugate.X86_64.input c.cpu = l.temp := a.input
  have right : BlsFp12Conjugate.X86_64.output c.cpu = l.queue := a.output
  have p := prepared_effect_of c.cpu c.boundary
  have ready := ready_callee c.cpu c.boundary p
  have done := after_neg c.cpu ready
  have fin := serial_abi c.cpu c.boundary p ready done
  refine ⟨⟨⟨fin.saved 0,fin.saved 3,fin.saved 5,
    fin.saved 1,fin.saved 2,fin.saved 4⟩,fin.pc,fin.stack,fin.live⟩,?_,?_⟩
  · have value := (congrArg Limbs.values (serial_words c.cpu c.boundary p ready done fin)).trans
      (conjugated_value _ c.boundary.canonicalInput)
    rw [left,right] at value
    exact value
  · intro addr away outside
    apply serial_outside c.cpu c.boundary p ready done fin
    rintro (w|stk)
    · change (BlsFp12Mul.whole (BlsFp12Conjugate.X86_64.output c.cpu)).Contains addr at w
      rw [right] at w
      exact away w
    · exact outside stk

#print axioms ConjArgs.outcome

end Crypto.BlsPairingCheck.X86_64
