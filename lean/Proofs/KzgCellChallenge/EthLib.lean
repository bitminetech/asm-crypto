import Reference.KzgCellChallenge
import EthLib.Cryptography.Kzg.Cells

set_option autoImplicit false
namespace Crypto.Kzg.CellChallenge
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (Bytes48 KZGCommitment KZGProof blsFieldToBytes
  computeVerifyCellKzgProofBatchChallenge)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.FrSub (modulus)

private theorem evals_fold (xs : List Fr) (acc : ByteArray) :
    xs.foldl (fun h v => h ++ ⟨(blsFieldToBytes v).toArray⟩) acc =
      acc ++ ⟨(xs.map fun v => (blsFieldToBytes v).toArray.toList).flatten.toArray⟩ := by
  induction xs generalizing acc with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih, ByteArray.append_assoc]
    congr 1

private theorem cell_fold (xs : Evaluations) (acc : ByteArray) :
    xs.toArray.toList.foldl (fun h v => h ++ ⟨(blsFieldToBytes v).toArray⟩) acc =
      acc ++ ⟨(encodeCell xs).toArray⟩ := by
  rw [evals_fold]
  simp [encodeCell, Vector.flatten, ← Array.toList_inj, Function.comp_def]

private theorem zip_pair {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ) :
    (xs.map f).zip (xs.map g) = xs.map (fun x => (f x,g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

def ethLibChallenge (cs : Array Bytes48) (es : Array Entry) : Fr :=
  computeVerifyCellKzgProofBatchChallenge (cs.map KZGCommitment.mk)
    (es.map fun e => e.commitmentIndex.toNat) (es.map fun e => e.cellIndex.toNat)
    (es.map fun e => e.evaluations.toArray) (es.map fun e => KZGProof.mk e.proof)

theorem ethLib_reference (cs : Array Bytes48) (es : Array Entry) :
    reference cs es = ethLibChallenge cs es := by
  unfold reference transcript ethLibChallenge computeVerifyCellKzgProofBatchChallenge
  simp only [← Array.foldl_toList]
  simp only [Array.size_map, Array.toList_map, Array.toList_zip,
    zip_pair, List.foldl_map, cell_fold, header, encodeEntry, eight, ByteArray.append_assoc]

theorem ethLib_bytes (cs : Array Bytes48) (es : Array Entry) :
    referenceBytes cs es = toLE 32 ((ethLibChallenge cs es).val * 2 ^ 256 % modulus) := by
  rw [referenceBytes, ethLib_reference]

#print axioms ethLib_bytes
end Crypto.Kzg.CellChallenge
