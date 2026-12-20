import Proofs.KzgVerifyKzgProof.Point

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

open EthLib.Cryptography.Kzg (TrustedSetup KzgError verifyKzgProof verifyKzgProofImpl
  bytesToKzgCommitment bytesToKzgProof validateKzgG1Point bytesToBlsField)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)

variable {v : Input} {c p : G1 Fp} {z y : Fr} {e : KzgError}

theorem invalid_commitment (h : validateKzgG1Point v.commitment = .error e) :
    reference v = .error (.invalidCommitment none) := by
  unfold reference verifyKzgProof bytesToKzgCommitment
  rw [(validation _).1,h]
  rfl

theorem invalid_z (hc : validateKzgG1Point v.commitment = .ok c)
    (h : bytesToBlsField v.z = .error e) : reference v = .error e := by
  unfold reference verifyKzgProof bytesToKzgCommitment
  rw [(validation _).1,hc,h]
  rfl

theorem invalid_y (hc : validateKzgG1Point v.commitment = .ok c)
    (hz : bytesToBlsField v.z = .ok z)
    (h : bytesToBlsField v.y = .error e) : reference v = .error e := by
  unfold reference verifyKzgProof bytesToKzgCommitment
  rw [(validation _).1,hc,hz,h]
  rfl

theorem invalid_proof (hc : validateKzgG1Point v.commitment = .ok c)
    (hz : bytesToBlsField v.z = .ok z) (hy : bytesToBlsField v.y = .ok y)
    (h : validateKzgG1Point v.proof = .error e) :
    reference v = .error (.invalidProof none) := by
  unfold reference verifyKzgProof bytesToKzgCommitment bytesToKzgProof
  rw [(validation v.commitment).1,hc,hz,hy,(validation v.proof).1,h]
  rfl

theorem accepted (hc : validateKzgG1Point v.commitment = .ok c)
    (hz : bytesToBlsField v.z = .ok z) (hy : bytesToBlsField v.y = .ok y)
    (hp : validateKzgG1Point v.proof = .ok p) :
    reference v = .ok (VerifyImpl.reference (check v c z y p)) := by
  unfold reference verifyKzgProof bytesToKzgCommitment bytesToKzgProof
  rw [(validation v.commitment).1,hc,hz,hy,(validation v.proof).1,hp]
  change (do
    let a ← EthLib.Cryptography.Kzg.uncompressG1 v.commitment
    let b ← EthLib.Cryptography.Kzg.uncompressG1 v.proof
    pure (verifyKzgProofImpl v.setup a z y b)) = _
  rw [(validation _).2 _ hc,(validation _).2 _ hp]
  rfl

#print axioms invalid_commitment
#print axioms invalid_z
#print axioms invalid_y
#print axioms invalid_proof
#print axioms accepted

end Crypto.Kzg.VerifyKzgProof
