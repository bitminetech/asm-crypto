import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pack
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Capacity
import Reference.KzgCellIndices

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
open EthLib.Cryptography.Kzg (Bytes48 KZGProof CosetEvals cellToCosetEvals validateKzgG1)
open EthLib.Cryptography.Kzg.Constants (CELLS_PER_EXT_BLOB)
open Crypto.Kzg.CellChallenge (Entry)
open Crypto.Reference.KzgCellIndices (IndexBytes indexValue check Status cellsPerExtendedBlob)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)

def indexBytes (xs : Array UInt64) : List IndexBytes :=
  xs.toList.map fun x => toLE 8 x.toNat

theorem checked_indices (xs : Array UInt64) :
    check (indexBytes xs) = .ok ↔
      ¬ xs.any (fun i => decide (CELLS_PER_EXT_BLOB ≤ i.toNat)) := by
  have decode (x : UInt64) : indexValue (toLE 8 x.toNat) = x.toNat := by
    unfold indexValue
    rw [ofLE_toLE,Nat.mod_eq_of_lt]
    exact x.toNat_lt
  have bound : CELLS_PER_EXT_BLOB = cellsPerExtendedBlob := by decide
  rw [check,Array.any_eq_true',bound]
  have test : (indexBytes xs).all (fun i => decide (indexValue i < cellsPerExtendedBlob)) ↔
      ¬ ∃ x ∈ xs, decide (cellsPerExtendedBlob ≤ x.toNat) = true := by
    simp only [indexBytes,List.all_map,List.all_eq_true,Function.comp_apply,decode,
      decide_eq_true_eq, Array.mem_def,not_exists,not_and,Nat.not_le]
  split
  · rename_i good
    exact iff_of_true rfl (test.mp good)
  · rename_i bad
    exact iff_of_false (by decide) (mt test.mpr bad)

theorem points (xs : Array Bytes48) :
    xs.all validateKzgG1 ↔ ∀ i : Fin xs.size, Crypto.KzgValidateG1.status xs[i.val] = 0 := by
  rw [Array.all_eq_true']
  constructor
  · intro h i
    exact (ComputeChallenge.validation _).mpr (h _ (Array.getElem_mem i.isLt))
  · intro h x mem
    obtain ⟨i,hi,e⟩ := Array.getElem_of_mem mem
    subst x
    exact (ComputeChallenge.validation _).mp (h ⟨i,hi⟩)

theorem indices (m : Nat) (xs : Array UInt64) :
    (¬ xs.any (fun i => decide (m ≤ i.toNat))) ↔ ∀ i : Fin xs.size, xs[i.val].toNat < m := by
  simp only [Array.any_eq_true',decide_eq_true_eq,not_exists,not_and,Nat.not_le]
  constructor
  · intro h i
    exact h _ (Array.getElem_mem i.isLt)
  · intro h x mem
    obtain ⟨i,hi,e⟩ := Array.getElem_of_mem mem
    subst x
    exact h ⟨i,hi⟩

def decode (q : Request) : BitVec 64 × Option (Vector UInt8 32) :=
  match q.cells.mapM cellToCosetEvals with
  | .error _ => (10, none)
  | .ok vs => (0,some (EthLib.Cryptography.Kzg.blsFieldToBytes
      (EthLib.Cryptography.Kzg.computeVerifyCellKzgProofBatchChallenge
        (q.commitments.map EthLib.Cryptography.Kzg.KZGCommitment.mk)
        (q.commitmentIndices.map UInt64.toNat) (q.cellIndices.map UInt64.toNat)
        vs (q.proofs.map KZGProof.mk))))

theorem rejected (q : Request) (i : Fin q.cells.size)
    (bad : BlobToPoly.status (fields q.cells[i.val]) ≠ 0) :
    decode q = (10,none) := by
  obtain ⟨e,h⟩ := cells_rejected _ _ bad
  rw [decode,h]

theorem success (q : Request) (vs : Array CosetEvals) (es : Array Entry)
    (ok : q.cells.mapM cellToCosetEvals = .ok vs) (p : Packed q vs es) :
    decode q = (0,some (FrToBytes.referenceBytes (CellChallenge.referenceBytes q.commitments es))) := by
  rw [decode,ok,field_bytes,CellChallenge.ethLibChallenge]
  simp only [← p.commits,← p.indices,← p.proofs,← p.evals, Array.map_map,Function.comp_def]

theorem pipeline (n : Nat) (q : Request) :
    reference n q =
      if n < required q then (1,none)
      else if ¬ Lengths q then (15,none)
      else if ¬ q.commitments.all validateKzgG1 then (13,none)
      else if q.commitmentIndices.any (fun i => decide (q.m ≤ i.toNat)) then (17,none)
      else if check (indexBytes q.cellIndices) ≠ .ok then (16,none)
      else if ¬ q.proofs.all validateKzgG1 then (14,none)
      else decode q := by
  have cell : check (indexBytes q.cellIndices) ≠ .ok ↔
      q.cellIndices.any (fun i => decide (CELLS_PER_EXT_BLOB ≤ i.toNat)) := by
    rw [Ne,checked_indices,not_not]
  simp only [reference,cell,decode]
  rfl

#print axioms pipeline
#print axioms success
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
