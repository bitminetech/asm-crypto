import Reference.KzgComputeKzgProof
import Proofs.KzgBlobToKzgCommitment.Reference
import Proofs.KzgProofImpl.Request
import Reference.KzgFrFromBytes
import Proofs.KzgExtendedCells.Reference
import Proofs.KzgG1Lincomb.Request
import Reference.BlsG1Compress

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.ComputeKzgProof

open EthLib.Cryptography.Kzg (TrustedSetup Blob KZGProof computeKzgProof blobToPolynomial
  bytesToBlsField blsFieldToBytes computeKzgProofImpl compressG1)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.BlobToPoly (status writtenPrefix prefixOutcome)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.FrInverse (decodeValue)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (readPoint)
open EthLib.Base.ByteOrder (toLE)

variable {z : Vector UInt8 32} {size : Nat} {setup : TrustedSetup} {blob : Blob}

theorem small (short : size < required) :
    reference size setup blob z = (1,none) := if_pos short

theorem rejected (fit : required ≤ size) (bad : status (fields blob) ≠ 0) :
    reference size setup blob z = (10,none) := by
  have short : (writtenPrefix (fields blob)).length ≠ (fields blob).length :=
    fun h => bad (if_pos h)
  have e := ComputeCells.parser blob
  rw [prefixOutcome,if_neg short] at e
  rw [reference,if_neg (Nat.not_lt.mpr fit),computeKzgProof]
  cases parse : blobToPolynomial blob with
  | error => rfl
  | ok v =>
    rw [parse] at e
    cases e

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrFromDigest (digestValue)
open EthLib.Base.ByteOrder (ofLE)

theorem decoded {bytes : ScalarBytes} {code : BitVec 64} {failure : Prop}
    (h : FrFromBytes.PinnedResult z code bytes failure) :
    (code = 0 ∧ ofLE bytes < modulus ∧ bytesToBlsField z = .ok (FrInverse.decode bytes)) ∨
    (code = 10 ∧ failure ∧ ∃ err, bytesToBlsField z = .error err) := by
  unfold FrFromBytes.PinnedResult at h
  unfold bytesToBlsField
  cases parse : Fr.fromBytesBE z with
  | ok a =>
    rw [parse] at h
    exact .inl ⟨h.1,h.2.1,congrArg Except.ok h.2.2.symm⟩
  | error e =>
    rw [parse] at h
    exact .inr ⟨h.1,h.2,_,rfl⟩

theorem rejected_z {poly : Array Fr} {err}
    (fit : required ≤ size) (parsed : blobToPolynomial blob = .ok poly)
    (bad : bytesToBlsField z = .error err) :
    reference size setup blob z = (10,none) := by
  rw [reference,if_neg (Nat.not_lt.mpr fit),computeKzgProof,parsed]
  change (match (bytesToBlsField z >>= fun x => computeKzgProofImpl setup poly x >>= fun v =>
      pure (v.1,blsFieldToBytes v.2)) with
    | .ok c => (0#64,some c)
    | .error _ => (10#64,none)) = _
  rw [bad]
  rfl

theorem success {poly : Array Fr} {x y : Fr} {p : KZGProof}
    (fit : required ≤ size)
    (parsed : blobToPolynomial blob = .ok poly)
    (atZ : bytesToBlsField z = .ok x)
    (eq : computeKzgProofImpl setup poly x = .ok (p,y)) :
    reference size setup blob z = (0,some (p,blsFieldToBytes y)) := by
  rw [reference,if_neg (Nat.not_lt.mpr fit),computeKzgProof,parsed]
  change (match (bytesToBlsField z >>= fun x => computeKzgProofImpl setup poly x >>= fun v =>
      pure (v.1,blsFieldToBytes v.2)) with
    | .ok c => (0#64,some c)
    | .error _ => (10#64,none)) = _
  rw [atZ]
  change (match (computeKzgProofImpl setup poly x >>= fun v =>
      pure (v.1,blsFieldToBytes v.2)) with
    | .ok c => (0#64,some c)
    | .error _ => (10#64,none)) = _
  rw [eq]
  rfl

theorem finished {r : ProofImpl.Request} {m t : Arm64.Memory}
    (fit : required ≤ size)
    (parsed : blobToPolynomial blob = .ok (r.eval.polynomial m).toArray)
    (atZ : bytesToBlsField z = .ok (r.eval.atZ m))
    (result : r.Result setup m t) :
    Crypto.BlsG1Neg.Valid (readPoint t r.out.base) ∧
    Crypto.BlsG1Double.onCurve (Crypto.BlsG1Double.decode (readPoint t r.out.base)) ∧
    reference size setup blob z =
      (0,some (⟨Crypto.BlsG1Compress.reference (readPoint t r.out.base)⟩,blsFieldToBytes (r.eval.answer m))) := by
  obtain ⟨p,out,_,eq⟩ := result.output
  have value : Crypto.BlsG1Affine.decode (readPoint t r.out.base) = p := out.value
  refine ⟨out.canonical,out.value.symm ▸ out.curve,?_⟩
  rw [Crypto.BlsG1Compress.reference,value]
  exact success fit parsed atZ eq

#print axioms finished
end Crypto.Kzg.ComputeKzgProof
