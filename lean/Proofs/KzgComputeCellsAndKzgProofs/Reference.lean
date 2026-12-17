import Proofs.KzgFk20.Request
import Reference.KzgComputeCellsAndKzgProofs
import Proofs.KzgBlobToPoly.ReferencePrefix
import Proofs.KzgEvalToCoeff.Reference
import Proofs.KzgComputeCells.Reference

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs
open EthLib.Cryptography.Kzg (Blob Cell KZGProof TrustedSetup computeCellsAndKzgProofsPolynomialcoeff fieldElementBytes blobToPolynomial computeCellsAndKzgProofs polynomialEvalToCoeff)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BlobToPoly (writtenPrefix prefixOutcome reference_outcome)
open Crypto.Kzg.FrInverse (encode encodeValue decodeValue decode_encodeValue encoded_canonical)
open Crypto.Kzg.Fft (Canonical Represents cells read_encoded decoded encoded)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder (toLE)

open Crypto.Kzg.ComputeCells (fields parser accepted coefficients)

theorem small {n : Nat} (st : TrustedSetup) (blob : Blob) (h : n < required) :
    reference n st blob = (1, none) := if_pos h

private theorem parse_error {α β ε : Type} {r : Except ε α} {f : α → β} {e : ε}
    (h : r.map f = .error e) : r = .error e := by
  cases r <;> simp [Except.map] at h ⊢
  exact h

theorem rejected {n : Nat} (st : TrustedSetup) {blob : Blob} (fit : required ≤ n)
    (bad : BlobToPoly.status (fields blob) ≠ 0) :
    reference n st blob = (10, none) := by
  have short : (writtenPrefix (fields blob)).length ≠ (fields blob).length := by
    intro h
    exact bad (if_pos h)
  have e := parser blob
  rw [prefixOutcome,if_neg short] at e
  have no := parse_error e
  rw [reference,if_neg (Nat.not_lt.mpr fit),computeCellsAndKzgProofs,no]
  rfl

private theorem decode_array (x : Array Fr) :
    ((x.toList.map encodeValue).map decodeValue).toArray = x := by
  simp [List.map_map,Function.comp_def,decode_encodeValue]


theorem finished {n : Nat} {blob : Blob} {st : TrustedSetup} {input : List Nat}
    {req : Fk20.Request} {m t : Arm64.Memory} (fit : required ≤ n)
    (parse : blobToPolynomial blob = .ok (input.map decodeValue).toArray)
    (transform : words req.input m 0 4096 = EvalToCoeff.reference input)
    (result : req.Result st m t) :
    reference n st blob = (0, some (ExtendedCells.readCells req.output t, Fk20.readProofs req.out t)) := by
  have decoded := BlobToKzgCommitment.values_array req.input m 4096
  rw [transform,EvalToCoeff.reference,decode_array] at decoded
  rw [Fk20.Request.Result,Fk20.reference,Fk20.Request.coefficients,← decoded] at result
  have actual : computeCellsAndKzgProofs st blob = .ok
      (ExtendedCells.readCells req.output t, Fk20.readProofs req.out t) := by
    rw [computeCellsAndKzgProofs,parse]
    exact result
  rw [reference,if_neg (Nat.not_lt.mpr fit),actual]

#print axioms finished
end Crypto.Kzg.ComputeCellsAndKzgProofs
