import Proofs.BlsPairingCheck.ARMPorts
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.ARMCarry
import Proofs.BlsFp12Conjugate.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.ARM64 (Returned)
open Crypto.BlsFp12Conjugate (Limbs conjugated_value)
open Crypto.BlsFp12Mul (values element)
open Crypto.BlsFp12Conjugate.ARM64 (Invocation complete sourceAddr targetAddr serial_platform
  prepared_effect ready_callee return_from_callee serial_abi actual_path serial_words serial_outside
  SamePublic public_trace prepared)

attribute [local irreducible] complete BlsFp12Conjugate.ARM64.prepared

theorem ConjArgs.outcome {base : Word} {l : Layout} {c : Invocation base}
    (a : ConjArgs l c.cpu) :
    Returned c.cpu (complete c.cpu) ∧
    values (memory (complete c.cpu)) l.queue = BlsFp12Conjugate.ethlibReference (element (memory c.cpu) l.temp) ∧
    Effect l.conjugate (BlsFp12Conjugate.ARM64.frameRegion c.cpu) (memory c.cpu) (memory (complete c.cpu)) := by
  have left : sourceAddr c.cpu = l.temp := a.input
  have right : targetAddr c.cpu = l.queue := a.output
  have p := prepared_effect c
  have ready := ready_callee c p
  have done := return_from_callee ready
  have fin := serial_abi p ready done
  obtain ⟨v,f,t,r⟩ := serial_platform c.cpu
  refine ⟨⟨⟨fin.saved 2,fin.saved 5,fin.saved 8,
    fin.saved 3,fin.saved 4,fin.saved 6,fin.saved 7,fin.saved 9,r,
    fin.saved 10,fin.saved 11,fin.saved 0,v,f,t⟩,fin.pc,fin.stack,fin.live⟩,?_,?_⟩
  · have value := (congrArg Limbs.values (serial_words p ready done fin)).trans
      (conjugated_value _ c.canonicalInput)
    rw [left,right] at value
    exact value
  · intro addr away outside
    apply serial_outside p ready done fin
    rintro (w|stk)
    · change (BlsFp12Mul.whole (targetAddr c.cpu)).Contains addr at w
      rw [right] at w
      exact away w
    · exact outside stk

#print axioms ConjArgs.outcome

end Crypto.BlsPairingCheck.ARM64
