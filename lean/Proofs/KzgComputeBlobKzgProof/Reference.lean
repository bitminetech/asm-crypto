import Reference.KzgComputeBlobKzgProof
import Proofs.KzgBlobToKzgCommitment.Reference
import Proofs.KzgProofImpl.Request
import Proofs.KzgComputeChallenge.Reference
import Proofs.KzgExtendedCells.Reference
import Proofs.KzgG1Lincomb.Request
import Reference.BlsG1Compress

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.ComputeBlobKzgProof

open EthLib.Cryptography.Kzg (TrustedSetup Blob KZGProof computeBlobKzgProof blobToPolynomial
  validateKzgG1 bytesToKzgCommitment computeChallenge Bytes48 computeKzgProofImpl compressG1)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.BlobToPoly (status writtenPrefix prefixOutcome)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.FrInverse (decodeValue)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (readPoint)
open EthLib.Base.ByteOrder (toLE)

variable {z : Bytes48} {size : Nat} {setup : TrustedSetup} {blob : Blob}

theorem small (short : size < required) :
    reference size setup blob z = (1,none) := if_pos short

theorem invalid (fit : required ≤ size) (bad : Crypto.KzgValidateG1.status z ≠ 0) :
    reference size setup blob z = (13,none) := by
  have fail := mt (ComputeChallenge.validation z).mpr bad
  rw [reference,if_neg (Nat.not_lt.mpr fit),computeBlobKzgProof,bytesToKzgCommitment,if_neg fail]
  rfl

theorem rejected (fit : required ≤ size) (valid : Crypto.KzgValidateG1.status z = 0)
    (bad : status (fields blob) ≠ 0) : reference size setup blob z = (10,none) := by
  have short : (writtenPrefix (fields blob)).length ≠ (fields blob).length :=
    fun h => bad (if_pos h)
  have e := ComputeCells.parser blob
  rw [prefixOutcome,if_neg short] at e
  have parse : blobToPolynomial blob = .error (.invalidFieldElement (some (0 + (writtenPrefix (fields blob)).length))) := by
    cases h : blobToPolynomial blob <;> rw [h] at e <;> cases e
    rfl
  rw [reference,if_neg (Nat.not_lt.mpr fit),computeBlobKzgProof,bytesToKzgCommitment,
    if_pos ((ComputeChallenge.validation z).mp valid),parse]
  rfl

theorem success {poly : Array Fr} {x y : Fr} {p : KZGProof}
    (fit : required ≤ size) (valid : Crypto.KzgValidateG1.status z = 0)
    (parsed : blobToPolynomial blob = .ok poly)
    (atZ : computeChallenge blob ⟨z⟩ = x)
    (eq : computeKzgProofImpl setup poly x = .ok (p,y)) :
    reference size setup blob z = (0,some p) := by
  rw [reference,if_neg (Nat.not_lt.mpr fit),computeBlobKzgProof,bytesToKzgCommitment,
    if_pos ((ComputeChallenge.validation z).mp valid),parsed]
  change (match (computeKzgProofImpl setup poly (computeChallenge blob ⟨z⟩) >>= fun v => pure v.1) with
    | .ok c => (0#64,some c)
    | .error (.invalidCommitment _) => (13#64,none)
    | .error _ => (10#64,none)) = _
  rw [atZ,eq]
  rfl

theorem finished {r : ProofImpl.Request} {m t : Arm64.Memory}
    (fit : required ≤ size)
    (parsed : blobToPolynomial blob = .ok (r.eval.polynomial m).toArray)
    (valid : Crypto.KzgValidateG1.status z = 0)
    (atZ : computeChallenge blob ⟨z⟩ = r.eval.atZ m)
    (result : r.Result setup m t) :
    Crypto.BlsG1Neg.Valid (readPoint t r.out.base) ∧
    Crypto.BlsG1Double.onCurve (Crypto.BlsG1Double.decode (readPoint t r.out.base)) ∧
    reference size setup blob z =
      (0,some ⟨Crypto.BlsG1Compress.reference (readPoint t r.out.base)⟩) := by
  obtain ⟨p,out,_,eq⟩ := result.output
  have value : Crypto.BlsG1Affine.decode (readPoint t r.out.base) = p := out.value
  refine ⟨out.canonical,out.value.symm ▸ out.curve,?_⟩
  rw [Crypto.BlsG1Compress.reference,value]
  exact success fit valid parsed atZ eq

#print axioms finished
end Crypto.Kzg.ComputeBlobKzgProof
