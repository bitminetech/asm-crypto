import Reference.KzgComputeCells
import Proofs.KzgBlobToPoly.ReferencePrefix
import Proofs.KzgEvalToCoeff.Reference
import Proofs.KzgExtendedCells.Cells

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCells
open EthLib.Cryptography.Kzg (Blob Cell fieldElementBytes blobToPolynomial computeCells polynomialEvalToCoeff)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BlobToPoly (writtenPrefix prefixOutcome reference_outcome)
open Crypto.Kzg.FrInverse (encode encodeValue decodeValue decode_encodeValue encoded_canonical)
open Crypto.Kzg.Fft (Canonical Represents cells read_encoded decoded encoded)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder (toLE)

def fields (blob : Blob) :=
  List.ofFn (n := 4096) fun i => fieldElementBytes (k := 4096) blob i

theorem small {n : Nat} (blob : Blob) (h : n < required) :
    reference n blob = (1, none) := if_pos h

theorem parser (blob : Blob) :
    (blobToPolynomial blob).map (·.map encode) =
      (prefixOutcome 0 (fields blob)).map List.toArray :=
  reference_outcome (count := 4096) blob

private theorem parse_error {α β ε : Type} {r : Except ε α} {f : α → β} {e : ε}
    (h : r.map f = .error e) : r = .error e := by
  cases r <;> simp [Except.map] at h ⊢
  exact h

private theorem parse_ok {α β ε : Type} {r : Except ε α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | error e => cases h
  | ok a => exact ⟨a,rfl,Except.ok.inj h⟩

theorem rejected {n : Nat} {blob : Blob} (fit : required ≤ n)
    (bad : BlobToPoly.status (fields blob) ≠ 0) :
    reference n blob = (10, none) := by
  have short : (writtenPrefix (fields blob)).length ≠ (fields blob).length := by
    intro h
    exact bad (if_pos h)
  have e := parser blob
  rw [prefixOutcome,if_neg short] at e
  have no := parse_error e
  rw [reference,if_neg (Nat.not_lt.mpr fit),computeCells,no]
  rfl

private theorem represents_prefix {k : Nat} {r : Region} {m : Arm64.Memory}
    (poly : Array Fr) (parsed : List FrSub.ScalarBytes) (len : parsed.length = k)
    (eq : poly.map encode = parsed.toArray)
    (written : ∀ i < parsed.length, some (toLE 32 (cells r m i)) = parsed[i]?)
    (fits : ∀ i, cells r m i < 2^256) :
    ∃ sz : poly.size = k, Represents (cells r m) (⟨poly,sz⟩ : Vector Fr k) := by
  have size : poly.size = k := by
    simpa only [Array.size_map,List.size_toArray,len] using congrArg Array.size eq
  refine ⟨size,?_⟩
  intro i hi
  have hi' : i < parsed.length := by rw [len];exact hi
  have a := written i hi'
  rw [List.getElem?_eq_getElem hi'] at a
  have a := Option.some.inj a
  have same := congrArg Array.toList eq
  rw [Array.toList_map,List.toList_toArray] at same
  have b := List.getElem_of_eq same (by rw [List.length_map,Array.length_toList,size];exact hi : i < (poly.toList.map encode).length)
  rw [List.getElem_map,Array.getElem_toList] at b
  have pair : toLE 32 (cells r m i) = encode (poly[i]'(by rw [size];exact hi)) := a.trans b.symm
  exact (BlobToPoly.montgomery_word _ (poly[i]'(by rw [size];exact hi)) (fits i) pair).1

theorem accepted {blob : Blob} {r : Region} {m : Arm64.Memory}
    (ok : BlobToPoly.status (fields blob) = 0)
    (written : ∀ i < (writtenPrefix (fields blob)).length,
      some (toLE 32 (cells r m i)) = (writtenPrefix (fields blob))[i]?)
    (fits : ∀ i, cells r m i < 2^256) :
    Canonical r m 4096 ∧
    blobToPolynomial blob = .ok ((words r m 0 4096).map decodeValue).toArray := by
  have full : (writtenPrefix (fields blob)).length = (fields blob).length := by
    by_contra fail
    rw [BlobToPoly.status,if_neg fail] at ok
    contradiction
  have len : (fields blob).length = 4096 := List.length_ofFn
  have e := parser blob
  rw [prefixOutcome,if_pos full] at e
  obtain ⟨poly,h,eq⟩ := parse_ok e
  rw [h]
  show Canonical r m 4096 ∧ _
  obtain ⟨sz,rep⟩ := represents_prefix poly _ (full.trans len) eq written fits
  exact ⟨fun i hi => (rep i hi).trans_lt (encoded_canonical _),by rw [read_encoded rep,decoded]⟩

theorem coefficients {r : Region} {m : Arm64.Memory} {input : List Nat}
    (result : words r m 0 4096 = EvalToCoeff.reference input) :
    Canonical r m 4096 := by
  intro i hi
  have ix : i < (words r m 0 4096).length := by rw [BatchInverse.words_length]; exact hi
  unfold EvalToCoeff.reference at result
  have e := List.getElem_of_eq result ix
  rw [QuotientInDomain.get_words _ _ _ _ _ hi,Nat.zero_add,List.getElem_map] at e
  exact e.trans_lt (encoded_canonical _)

private theorem decode_array (x : Array Fr) :
    ((x.toList.map encodeValue).map decodeValue).toArray = x := by
  simp [List.map_map,Function.comp_def,decode_encodeValue]

theorem finished {n : Nat} {blob : Blob} {input coeff : List Nat} {out : Array Cell}
    (fit : required ≤ n)
    (parse : blobToPolynomial blob = .ok (input.map decodeValue).toArray)
    (transform : coeff = EvalToCoeff.reference input)
    (result : out = ExtendedCells.reference coeff) :
    reference n blob = (0, some out) := by
  have actual : computeCells blob = .ok
      (EthLib.Cryptography.Kzg.cellsOfExtendedEvaluations
        (EthLib.Cryptography.Kzg.extendedEvaluations (polynomialEvalToCoeff (input.map decodeValue).toArray))) := by
    rw [computeCells,parse]
    rfl
  rw [reference,if_neg (Nat.not_lt.mpr fit),actual,result,transform,
    ExtendedCells.reference,ExtendedCells.evaluations,EvalToCoeff.reference,decode_array]

#print axioms accepted
#print axioms finished
end Crypto.Kzg.ComputeCells
