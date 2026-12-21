import Proofs.KzgRecoverCellsAndKzgProofs.Scatter

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open EthLib.Cryptography.Kzg (addPolynomialcoeff multiplyPolynomialcoeff vanishingPolynomialcoeff
  PolynomialCoeff constructVanishingPolynomial)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Montgomery

namespace Pipeline

open EthLib.Cryptography.Kzg (CellIndex CosetEvals cell_slot_lt computeRootsOfUnity
  fftField cosetFftField recoverPolynomialcoeff cellToCosetEvals)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)
open EthLib.Cryptography.Kzg.Constants
open Crypto.Reference.KzgCellIndices (indexValue)
open BatchImages.ArrayLengths (parsed_size fft_size shift_size)

def rows (v : Input) (cells : Array CosetEvals) (n : Nat) :=
  (((v.indices.map indexValue).toArray.zip cells).extract 0 n).foldl scatter empty

variable {v : Input} {cells : Array CosetEvals}

theorem rowsZero : rows v cells 0 = empty := by simp [rows]

theorem rowsStep (size : cells.size = v.indices.length) {i : Nat} (lt : i < v.indices.length) :
    rows v cells (i+1) = scatter (rows v cells i) (indexValue v.indices[i],cells[i]'(by omega)) := by
  have len : i < ((v.indices.map indexValue).toArray.zip cells).size := by simpa [size] using lt
  rw [rows,Array.extract_succ_right (by omega) len,Array.foldl_push]
  simp only [Array.getElem_zip,List.getElem_toArray,List.getElem_map]
  rfl

theorem rowsDone (size : cells.size = v.indices.length) :
    rows v cells v.indices.length = filled v cells := by
  have len : ((v.indices.map indexValue).toArray.zip cells).size = v.indices.length := by simp [size]
  unfold rows filled
  rw [← len,Array.extract_size]

def gaps (v : Input) (n : Nat) :=
  (Array.range n).filter fun i => !(v.indices.map indexValue).toArray.contains i

theorem gapsZero : gaps v 0 = #[] := by rfl

theorem gapsStep (v : Input) (n : Nat) :
    gaps v (n+1) = if (v.indices.map indexValue).toArray.contains n then
      gaps v n else (gaps v n).push n := by
  rw [gaps,Array.range_succ,← Array.push_eq_append,Array.filter_push]
  cases (v.indices.map indexValue).toArray.contains n <;> simp only [Bool.not_true,
    Bool.not_false,Bool.false_eq_true,if_false,if_true,gaps]

theorem gapsDone : gaps v 128 = absent v := rfl

theorem gapsSize (h : Ready v) {i : Nat} (lt : i ≤ 128) : (gaps v i).size ≤ 64 := by
  induction lt using Nat.decreasingInduction with
  | self => exact valid_missing _ h.lo h.valid h.ordered
  | of_succ i _ ih =>
    rw [gapsStep] at ih
    split at ih
    · exact ih
    · rw [Array.size_push] at ih
      omega

#print axioms rowsZero
#print axioms rowsStep
#print axioms rowsDone
#print axioms gapsZero
#print axioms gapsStep
#print axioms gapsDone
#print axioms gapsSize
end Pipeline
end Crypto.Kzg.RecoverCellsAndKzgProofs
