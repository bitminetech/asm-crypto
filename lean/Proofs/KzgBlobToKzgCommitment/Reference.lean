import Reference.KzgBlobToKzgCommitment
import Proofs.KzgComputeCells.Reference
import Proofs.KzgG1Lincomb.Request
import Reference.BlsG1Compress

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.BlobToKzgCommitment

open EthLib.Cryptography.Kzg (TrustedSetup Blob KZGCommitment blobToKzgCommitment blobToPolynomial
  g1LincombPoints compressG1)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.BlobToPoly (status writtenPrefix prefixOutcome)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.FrInverse (decodeValue)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (readPoint)
open EthLib.Base.ByteOrder (toLE)

variable {size : Nat} {setup : TrustedSetup} {blob : Blob}

theorem small (short : size < required) :
    reference size setup blob = (1,none) := if_pos short

theorem rejected (fit : required ≤ size) (bad : status (fields blob) ≠ 0) :
    reference size setup blob = (10,none) := by
  have short : (writtenPrefix (fields blob)).length ≠ (fields blob).length :=
    fun h => bad (if_pos h)
  have e := ComputeCells.parser blob
  rw [prefixOutcome,if_neg short] at e
  rw [reference,if_neg (Nat.not_lt.mpr fit),blobToKzgCommitment]
  cases parse : blobToPolynomial blob with
  | error => rfl
  | ok v =>
    rw [parse] at e
    cases e

theorem values_array (r : Region) (m : Arm64.Memory) (n : Nat) :
    ((words r m 0 n).map decodeValue).toArray = (Fft.values r m n).toArray := by
  apply Array.ext
  · simp only [List.size_toArray,List.length_map,BatchInverse.words_length,Vector.size_toArray]
  · intro i hi hj
    have lt : i < n := by simpa only [Vector.size_toArray] using hj
    simp only [List.getElem_toArray,List.getElem_map,QuotientInDomain.get_words _ _ _ _ _ lt,
      Nat.zero_add,Fft.values,Vector.getElem_toArray,Vector.getElem_ofFn,Fft.cells]

theorem accepted {r : Region} {m : Arm64.Memory}
    (ok : status (fields blob) = 0)
    (written : ∀ i < (writtenPrefix (fields blob)).length,
      some (toLE 32 (Fft.cells r m i)) = (writtenPrefix (fields blob))[i]?)
    (fits : ∀ i, Fft.cells r m i < 2^256) :
    Fft.Canonical r m 4096 ∧ blobToPolynomial blob = .ok (Fft.values r m 4096).toArray := by
  rw [← values_array]
  exact ComputeCells.accepted ok written fits

theorem finished {r : G1Lincomb.Request} {m t : Arm64.Memory} {code : BitVec 64}
    (fit : required ≤ size) (room : G1Lincomb.required r.n ≤ r.size)
    (points : (r.src m).toArray = setup.g1LagrangeBrp.toArray)
    (poly : blobToPolynomial blob = .ok (r.xs m).toArray)
    (result : r.Result m t code) :
    code = 0 ∧ Crypto.BlsG1Neg.Valid (readPoint t r.out.base) ∧
    Crypto.BlsG1Double.onCurve (Crypto.BlsG1Double.decode (readPoint t r.out.base)) ∧
    reference size setup blob = (0, some ⟨Crypto.BlsG1Compress.reference (readPoint t r.out.base)⟩) := by
  have ok := result.2.2.1 room
  obtain ⟨p,h,out⟩ := result.2.1 ok
  have combine : g1LincombPoints (r.src m).toArray (r.xs m).toArray = .ok p := by
    unfold G1Lincomb.reference at h
    rw [Vector.size_toArray,if_neg (Nat.not_lt.mpr room)] at h
    split at h <;> simp_all only [Option.some.injEq,reduceCtorEq]
  have value : Crypto.BlsG1Affine.decode (readPoint t r.out.base) = p := out.value
  refine ⟨ok,out.canonical,out.value.symm ▸ out.curve,?_⟩
  rw [reference,if_neg (Nat.not_lt.mpr fit),blobToKzgCommitment,poly,← points,
    Crypto.BlsG1Compress.reference,value]
  change (match (g1LincombPoints (r.src m).toArray (r.xs m).toArray >>= fun x =>
      pure (⟨compressG1 x⟩ : KZGCommitment)) with
    | .ok c => (0#64,some c)
    | .error _ => (10#64,none)) = _
  rw [combine]
  rfl

#print axioms finished
end Crypto.Kzg.BlobToKzgCommitment
