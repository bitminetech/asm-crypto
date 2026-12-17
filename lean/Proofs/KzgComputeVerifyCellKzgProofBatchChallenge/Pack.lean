import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Parser
import Proofs.KzgComputeChallenge.Reference

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
open EthLib.Cryptography.Kzg (Bytes48 Cell KZGProof CosetEvals cellToCosetEvals blsFieldToBytes)
open Crypto.Kzg.CellChallenge (Entry Evaluations encodeCell)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue encoded_canonical)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)

private theorem list_complete {α β ε : Type} (f : α → Except ε β) (xs : List α)
    (valid : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,head⟩ := valid x (by simp)
    obtain ⟨ys,tail⟩ := ih fun z h => valid z (List.mem_cons_of_mem _ h)
    rw [List.mapM_cons,head,tail]
    exact ⟨y::ys,rfl⟩

theorem cells_complete (xs : Array Cell)
    (good : ∀ i : Fin xs.size, BlobToPoly.status (fields xs[i.val]) = 0) :
    ∃ vs, xs.mapM cellToCosetEvals = .ok vs := by
  have allGood : ∀ x ∈ xs.toList, ∃ y, cellToCosetEvals x = .ok y := by
    intro x mem
    obtain ⟨i,h,eq⟩ := Array.getElem_of_mem (show x ∈ xs from by simpa using mem)
    subst x
    exact (parse_status _).mp (good ⟨i,h⟩)
  obtain ⟨ys,h⟩ := list_complete _ _ allGood
  rw [Array.mapM_eq_mapM_toList,h]
  exact ⟨ys.toArray,rfl⟩

theorem cells_rejected (xs : Array Cell) (i : Fin xs.size)
    (bad : BlobToPoly.status (fields xs[i.val]) ≠ 0) :
    ∃ e, xs.mapM cellToCosetEvals = .error e := by
  cases h : xs.mapM cellToCosetEvals with
  | error e => exact ⟨e,rfl⟩
  | ok ys =>
    obtain ⟨len,each⟩ := array_success _ _ _ h
    exact False.elim (bad ((parse_status _).mpr ⟨_,each i.val i.isLt (len.symm ▸ i.isLt)⟩))

structure Packed (q : Request) (vs : Array CosetEvals) (es : Array Entry) : Prop where
  size : es.size = q.n
  commits : es.map (fun e => e.commitmentIndex) = q.commitmentIndices
  indices : es.map (fun e => e.cellIndex) = q.cellIndices
  cells : es.map (fun e => encodeCell e.evaluations) = q.cells
  evals : es.map (fun e => e.evaluations.toArray) = vs
  proofs : es.map (fun e => e.proof) = q.proofs

theorem pack (q : Request) (len : Lengths q) (vs : Array CosetEvals)
    (ok : q.cells.mapM cellToCosetEvals = .ok vs) : ∃ es, Packed q vs es := by
  obtain ⟨size,each⟩ := array_success _ _ _ ok
  have count := size.trans len.2.1
  have images : ∀ i : Fin q.n, ∃ v : Evaluations,
      v.toArray = vs[i.val]'(count.symm ▸ i.isLt) ∧
      encodeCell v = q.cells[i.val]'(len.2.1.symm ▸ i.isLt) :=
    fun i => canonical_cell _ _ (each i.val _ _)
  let entry (i : Fin q.n) : Entry :=
    ⟨q.commitmentIndices[i.val], q.cellIndices[i.val]'(len.1.symm ▸ i.isLt),
     (images i).choose, q.proofs[i.val]'(len.2.2.symm ▸ i.isLt)⟩
  refine ⟨Array.ofFn entry, Array.size_ofFn, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply Array.ext
    · simp only [Array.size_map, Array.size_ofFn, len.1, len.2.1, len.2.2, count, Request.n]
    intro i hi hj
    simp only [Array.size_map,Array.size_ofFn] at hi
    simp only [Array.getElem_map,Array.getElem_ofFn,entry] <;>
      first | exact (images ⟨i,hi⟩).choose_spec.1 | exact (images ⟨i,hi⟩).choose_spec.2

theorem field_bytes (cs : Array Bytes48) (es : Array Entry) :
    FrToBytes.referenceBytes (CellChallenge.referenceBytes cs es) =
      blsFieldToBytes (CellChallenge.ethLibChallenge cs es) := by
  rw [CellChallenge.ethLib_bytes]
  change FrToBytes.referenceBytes (toLE 32 (encodeValue (CellChallenge.ethLibChallenge cs es))) = _
  apply Vector.toList_inj.mp
  rw [FrToBytes.reference_layout,FrInverse.decode,ofLE_toLE,
    Nat.mod_eq_of_lt ((encoded_canonical _).trans (by decide)),decode_encodeValue]
  rfl

#print axioms pack
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
