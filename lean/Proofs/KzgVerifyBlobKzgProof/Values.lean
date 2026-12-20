import Proofs.KzgVerifyBlobKzgProof.Workspace
import Proofs.KzgVerifyBlobKzgProof.Ready
import Proofs.KzgComputeBlobKzgProof.Reference

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.Kzg.BatchInverse (slot scalar_same words words_same words_length residue)
open Crypto.Kzg.Fft (Canonical cells)
open Crypto.Kzg.BlobToKzgCommitment (values_array)
open Crypto.Kzg.QuotientInDomain (get_words read_scalar)
open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.BlobToPoly (writtenPrefix prefixOutcome)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE ofLE)
open EthLib.Cryptography.Kzg (blobToPolynomial)
open EthLib.Cryptography.Bls (Fr)

variable {l : Layout} {v : Input} {m n : Arm64.Memory}

structure PolynomialAt (l : Layout) (v : Input) (m : Arm64.Memory) : Prop where
  canonical : Canonical l.poly m 4096
  value : blobToPolynomial v.blob = .ok (l.eval.polynomial m).toArray

theorem move_poly (valid : l.poly.Valid) (same : ∀ p, l.poly.Contains p → n.cells p = m.cells p) :
    words l.poly n 0 4096 = words l.poly m 0 4096 ∧
    (Canonical l.poly m 4096 → Canonical l.poly n 4096) := by
  have fits (i : Nat) (hi : i < 4096) : 32 * i + 32 ≤ l.poly.bytes := by
    change 32 * i + 32 ≤ 131072
    omega
  have eq (i : Nat) (hi : i < 4096) (p : Address) (hit : (slot l.poly i).Contains p) :
      n.cells p = m.cells p :=
    same p (regionSlice_inside _ _ _ valid (fits i hi) p hit)
  constructor
  · exact words_same valid _ _ (by change 32 * (0 + 4096) ≤ 131072;decide)
      (fun i _ hi => eq i hi)
  · intro h i hi
    rw [cells,scalar_same (a := slot l.poly i) (regionSlice_valid _ _ _ valid (fits i hi)) rfl (eq i hi)]
    exact h i hi



theorem PolynomialAt.keep (h : PolynomialAt l v m) (w : Workspace l v)
    (same : Unchanged m n l.poly) : PolynomialAt l v n := by
  obtain ⟨eq,ok⟩ := move_poly (l := l) w.poly same
  refine ⟨ok h.canonical,?_⟩
  change blobToPolynomial v.blob = .ok ((words l.poly n 0 4096).map FrInverse.decodeValue).toArray
  rw [eq]
  exact h.value

theorem PolynomialAt.of_parse (ok : BlobToPoly.status (fields v.blob) = 0)
    (written : ∀ i < (writtenPrefix (fields v.blob)).length,
      some (toLE 32 (cells l.poly m i)) = (writtenPrefix (fields v.blob))[i]?) :
    PolynomialAt l v m := by
  have fits : ∀ i, cells l.poly m i < 2^256 := fun i =>
    (Crypto.P256.ModAdd.ARM64.readLimbs m (slot l.poly i).base).value_lt
  obtain ⟨canon,value⟩ := BlobToKzgCommitment.accepted (r := l.poly) (m := m) ok written fits
  refine ⟨canon,?_⟩
  change blobToPolynomial v.blob = .ok ((words l.poly m 0 4096).map FrInverse.decodeValue).toArray
  rw [values_array,value]

theorem parser_error (bad : BlobToPoly.status (fields v.blob) ≠ 0) :
    blobToPolynomial v.blob = .error (.invalidFieldElement (some (0 + (writtenPrefix (fields v.blob)).length))) := by
  have short : (writtenPrefix (fields v.blob)).length ≠ (fields v.blob).length :=
    fun h => bad (if_pos h)
  have e := ComputeCells.parser v.blob
  rw [prefixOutcome,if_neg short] at e
  cases h : blobToPolynomial v.blob <;> rw [h] at e <;> cases e
  rfl

theorem encoded {p : Address} {x : Fr} (e : residue m p = FrInverse.encodeValue x) :
    VerifyImpl.ScalarAt m p x := by
  have h : ofLE (VerifyImpl.field m p) = FrInverse.encodeValue x :=
    (VerifyImpl.field_value m p).trans e
  refine ⟨?_,?_⟩
  · unfold KzgFrNeg.Valid
    rw [h]
    exact FrInverse.encoded_canonical _
  · rw [FrInverse.decode,h,FrInverse.decode_encodeValue]

theorem Z.of_hash (h : readBytes m l.worker.z 32 = Challenge.referenceBytes v.blob v.commitment) :
    Z l v m := by
  refine ⟨challenge v,rfl,encoded ?_⟩
  rw [read_scalar,h,Challenge.referenceBytes_eq_computeChallenge]
  change ofLE (toLE 32 (FrInverse.encodeValue (challenge v))) = _
  rw [EthLib.Base.ByteOrder.ofLE_toLE,Nat.mod_eq_of_lt ((FrInverse.encoded_canonical _).trans (by decide))]

theorem Z.value (h : Z l v m) : l.eval.atZ m = challenge v := by
  obtain ⟨z,hz,atZ⟩ := h
  rw [hz]
  have value := atZ.decoded
  rw [FrInverse.decode,VerifyImpl.field_value] at value
  exact value

theorem PolynomialAt.inputs (h : PolynomialAt l v m) (a : Z l v m) : l.eval.Canonical m := by
  obtain ⟨z,hz,s⟩ := a
  have cmp := s.canonical
  rw [KzgFrNeg.Valid,VerifyImpl.field_value] at cmp
  refine ⟨cmp,?_⟩
  change ∀ w ∈ words l.poly m 0 4096, w < FrSub.modulus
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have lt : i < 4096 := by rwa [words_length] at hi
  rw [get_words _ _ _ _ _ lt,Nat.zero_add]
  exact h.canonical i lt

theorem Y.of_eval (h : PolynomialAt l v m) (a : Z l v m)
    (output : residue n l.eval.result = FrInverse.encodeValue (l.eval.answer m)) :
    Y l v n := by
  refine ⟨l.eval.answer m,⟨_,h.value,?_⟩,encoded output⟩
  rw [← a.value]
  exact Evaluate.upstream _ _ (Evaluate.Request.poly_length l.eval m)

#print axioms move_poly
#print axioms PolynomialAt.keep
#print axioms PolynomialAt.of_parse
#print axioms parser_error
#print axioms encoded
#print axioms Z.of_hash
#print axioms Z.value
#print axioms PolynomialAt.inputs
#print axioms Y.of_eval

end Crypto.Kzg.VerifyBlobKzgProof
