import Reference.KzgVerifyKzgProof
import Proofs.KzgVerifyImpl.Operands

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

open EthLib.Cryptography.Kzg (bytesToBlsField)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.Kzg.FrFromBytes (PinnedResult)
open Crypto.Kzg.VerifyImpl (ScalarAt field)

variable {m : Arm64.Memory} {p : Word} {b : ScalarBytes} {r : Word} {rollback : Prop}

theorem field_outcome (h : PinnedResult b r (field m p) rollback) :
    (∃ x, bytesToBlsField b = .ok x ∧ r = 0 ∧ ScalarAt m p x) ∨
    (bytesToBlsField b = .error (.invalidFieldElement none) ∧ r = 10 ∧ rollback) := by
  unfold PinnedResult at h
  unfold bytesToBlsField
  cases g : Fr.fromBytesBE b with
  | error e =>
    rw [g] at h
    exact .inr ⟨rfl,h⟩
  | ok x =>
    rw [g] at h
    exact .inl ⟨x,rfl,h.1,h.2.1,h.2.2⟩

#print axioms field_outcome

end Crypto.Kzg.VerifyKzgProof
