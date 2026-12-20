import Reference.KzgVerifyBlobKzgProof
import Proofs.KzgVerifyKzgProof.Point

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof

open EthLib.Cryptography.Kzg (TrustedSetup KzgError verifyBlobKzgProof verifyKzgProofImpl
  bytesToKzgCommitment bytesToKzgProof validateKzgG1Point blobToPolynomial Polynomial
  evaluatePolynomialInEvaluationForm)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)
open Crypto.Kzg.VerifyKzgProof (validation)

variable {v : Input} {c p : G1 Fp} {z y : Fr} {e : KzgError} {poly : Polynomial}

theorem invalid_commitment (h : validateKzgG1Point v.commitment = .error e) :
    reference v = .error (.invalidCommitment none) := by
  unfold reference verifyBlobKzgProof bytesToKzgCommitment
  rw [(validation _).1,h]
  rfl

theorem invalid_blob (hc : validateKzgG1Point v.commitment = .ok c)
    (bad : blobToPolynomial v.blob = .error e) : reference v = .error e := by
  unfold reference verifyBlobKzgProof bytesToKzgCommitment
  rw [(validation _).1,hc,bad]
  rfl

theorem invalid_proof (hc : validateKzgG1Point v.commitment = .ok c)
    (parsed : blobToPolynomial v.blob = .ok poly) (hz : challenge v = z)
    (hy : evaluatePolynomialInEvaluationForm poly z = .ok y)
    (bad : validateKzgG1Point v.proof = .error e) :
    reference v = .error (.invalidProof none) := by
  unfold reference verifyBlobKzgProof bytesToKzgCommitment bytesToKzgProof
  rw [(validation v.commitment).1,hc,parsed,(validation v.proof).1,bad]
  change (do
    let _ ← evaluatePolynomialInEvaluationForm poly (challenge v)
    throw (KzgError.invalidProof none)) = _
  rw [hz,hy]
  rfl

theorem accepted (hc : validateKzgG1Point v.commitment = .ok c)
    (parsed : blobToPolynomial v.blob = .ok poly) (hz : challenge v = z)
    (hy : evaluatePolynomialInEvaluationForm poly z = .ok y)
    (hp : validateKzgG1Point v.proof = .ok p) :
    reference v = .ok (VerifyImpl.reference (check v c z y p)) := by
  unfold reference verifyBlobKzgProof bytesToKzgCommitment bytesToKzgProof
  rw [(validation v.commitment).1,hc,parsed,(validation v.proof).1,hp]
  change (do
    let value ← evaluatePolynomialInEvaluationForm poly (challenge v)
    let a ← EthLib.Cryptography.Kzg.uncompressG1 v.commitment
    let b ← EthLib.Cryptography.Kzg.uncompressG1 v.proof
    pure (verifyKzgProofImpl v.setup a (challenge v) value b)) = _
  rw [hz,hy,(validation _).2 _ hc,(validation _).2 _ hp]
  rfl

#print axioms invalid_commitment
#print axioms invalid_blob
#print axioms invalid_proof
#print axioms accepted

end Crypto.Kzg.VerifyBlobKzgProof
