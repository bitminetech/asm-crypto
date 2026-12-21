import Proofs.KzgVerifyCellKzgProofBatch.CellRow
import Proofs.KzgBlobToKzgCommitment.Reference

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.CellRow
open ComputeVerifyCellKzgProofBatchChallenge (fields parser parse_status)
open EthLib.Cryptography.Kzg (Cell cellToCosetEvals)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BlobToPoly (writtenPrefix prefixOutcome reference_outcome)
open Crypto.Kzg.FrInverse (encode encodeValue decodeValue decode_encodeValue encoded_canonical)
open Crypto.Kzg.Fft (Canonical Represents cells read_encoded decoded encoded)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder (toLE)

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

structure Parsed (r : CellRow) (b : Cell) (m : Arm64.Memory) (code : BitVec 64) : Prop where
  status : code = BlobToPoly.status (fields b)
  filled : ∀ j < (writtenPrefix (fields b)).length,
    some (toLE 32 (Fft.cells r.poly m j)) = (writtenPrefix (fields b))[j]?

theorem Parsed.result {r : CellRow} {b : Cell} {m : Arm64.Memory} {code : BitVec 64}
    (h : Parsed r b m code) :
    (code = 0 ∧ Canonical r.poly m 64 ∧
      cellToCosetEvals b = .ok (Fft.values r.poly m 64).toArray) ∨
    (code = 10 ∧ ∃ e, cellToCosetEvals b = .error e) := by
  cases parsed : cellToCosetEvals b with
  | error e =>
    refine .inr ⟨?_,e,rfl⟩
    rw [h.status,BlobToPoly.status]
    split
    · rename_i full
      obtain ⟨_,ok⟩ := (parse_status b).mp (if_pos full)
      rw [parsed] at ok
      cases ok
    rfl
  | ok values =>
    have zero := (parse_status b).mpr ⟨_,parsed⟩
    have full : (writtenPrefix (fields b)).length = (fields b).length := by
      by_contra fail
      rw [BlobToPoly.status,if_neg fail] at zero
      contradiction
    have e := parser b
    rw [parsed,prefixOutcome,if_pos full] at e
    have len : (fields b).length = 64 := List.length_ofFn
    obtain ⟨sz,rep⟩ := represents_prefix values _ (full.trans len) (Except.ok.inj e) h.filled
      (fun i => (Crypto.P256.ModAdd.ARM64.readLimbs m (BatchInverse.slot r.poly i).base).value_lt)
    refine .inl ⟨h.status.trans zero,fun i hi => (rep i hi).trans_lt (encoded_canonical _),?_⟩
    rw [← BlobToKzgCommitment.values_array,read_encoded rep,decoded]

#print axioms Parsed.result
end Crypto.Kzg.VerifyCellKzgProofBatch.CellRow
