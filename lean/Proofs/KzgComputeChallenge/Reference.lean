import Reference.KzgComputeChallenge
import Reference.KzgChallenge
import Reference.KzgValidateG1
import Proofs.KzgComputeCells.Reference

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace Crypto.Kzg.ComputeChallenge
open EthLib.Cryptography.Kzg (Blob Bytes48 blobToPolynomial bytesToKzgCommitment
  validateKzgG1 validateKzgG1Point computeChallenge blsFieldToBytes)
open EthLib.Cryptography.Kzg.Constants (G1_POINT_AT_INFINITY)
open EthLib.Cryptography.Bls (G1)
open Crypto.Kzg.BlobToPoly (prefixOutcome writtenPrefix)
open Crypto.Kzg.ComputeCells (parser fields)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue encoded_canonical)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)

theorem validation (b : Bytes48) :
    (Crypto.KzgValidateG1.status b = 0) ↔ validateKzgG1 b = true := by
  unfold Crypto.KzgValidateG1.status Crypto.KzgValidateG1.reference validateKzgG1Point validateKzgG1
  by_cases inf : b = G1_POINT_AT_INFINITY
  · simp only [beq_iff_eq,if_pos inf]
    exact iff_of_true rfl trivial
  simp only [beq_iff_eq,if_neg inf,G1.keyValidate]
  cases G1.keyValidatePoint b
  · exact iff_of_false (by change (5#64 : BitVec 64) ≠ 0;decide) (by change false ≠ true;decide)
  · exact iff_of_true rfl rfl

theorem field_bytes (blob : Blob) (b : Bytes48) :
    FrToBytes.referenceBytes (Challenge.referenceBytes blob b) =
      blsFieldToBytes (computeChallenge blob ⟨b⟩) := by
  change FrToBytes.referenceBytes (toLE 32 (encodeValue (Challenge.reference blob b))) = _
  apply Vector.toList_inj.mp
  rw [FrToBytes.reference_layout,FrInverse.decode,ofLE_toLE,
    Nat.mod_eq_of_lt ((encoded_canonical _).trans (by decide)),decode_encodeValue]
  rfl

private theorem parse_error {α β ε : Type} {r : Except ε α} {f : α → β} {e : ε}
    (h : r.map f = .error e) : r = .error e := by
  cases r <;> simp [Except.map] at h ⊢
  exact h

private theorem parse_ok {α β ε : Type} {r : Except ε α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | error e => cases h
  | ok a => exact ⟨a,rfl,Except.ok.inj h⟩

theorem pipeline (n : Nat) (blob : Blob) (b : Bytes48) :
    reference n blob b =
    if n < required then (1,none)
    else if BlobToPoly.status (fields blob) ≠ 0 then (10,none)
    else if Crypto.KzgValidateG1.status b ≠ 0 then (13,none)
    else (0,some (FrToBytes.referenceBytes (Challenge.referenceBytes blob b))) := by
  rw [reference]
  by_cases short : n < required
  · rw [if_pos short,if_pos short]
  rw [if_neg short,if_neg short,BlobToPoly.status,field_bytes]
  have h := parser blob
  unfold prefixOutcome at h
  split at h
  · rename_i len
    rw [if_pos len,if_neg (not_not.mpr rfl)]
    obtain ⟨poly,parse,_⟩ := parse_ok h
    rw [parse]
    change (match bytesToKzgCommitment b with
      | .error _ => (13#64,none)
      | .ok c => (0#64,some (blsFieldToBytes (computeChallenge blob c)))) = _
    unfold bytesToKzgCommitment
    by_cases valid : Crypto.KzgValidateG1.status b = 0
    · rw [if_neg (not_not.mpr valid),if_pos ((validation b).mp valid)]
      rfl
    · rw [if_pos valid,if_neg (mt (validation b).mpr valid)]
      rfl
  · rename_i len
    rw [if_neg len,if_pos (by decide)]
    rw [parse_error h]

#print axioms pipeline
end Crypto.Kzg.ComputeChallenge
