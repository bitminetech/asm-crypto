import Proofs.KzgRecoverCellsAndKzgProofs.Pipeline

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

def copy (acc : Block) (ci : Nat) (cell : CosetEvals) (valid : ci < CELLS_PER_EXT_BLOB) (n : Nat) :=
  ((Array.finRange FIELD_ELEMENTS_PER_CELL).extract 0 n).foldl (put ci cell valid) acc

variable {acc : Block} {ci : Nat} {cell : CosetEvals} {n : Nat} {valid : ci < CELLS_PER_EXT_BLOB}

theorem copyZero : copy acc ci cell valid 0 = acc := by simp [copy]

theorem copyStep (lt : n < FIELD_ELEMENTS_PER_CELL) :
    copy acc ci cell valid (n+1) = put ci cell valid (copy acc ci cell valid n) ⟨n,lt⟩ := by
  have len : n < (Array.finRange FIELD_ELEMENTS_PER_CELL).size := by simpa using lt
  rw [copy,Array.extract_succ_right (by omega) len,Array.foldl_push,Array.getElem_finRange]
  rfl

theorem copyValue (bound : n ≤ 64) (k : Nat) (lt : k < FIELD_ELEMENTS_PER_EXT_BLOB) :
    (copy acc ci cell valid n)[k] =
      if 64 * ci ≤ k ∧ k < 64 * ci + n then Factor.coeff cell (k - 64 * ci) else acc[k] := by
  induction n with
  | zero => rw [copyZero,if_neg (by omega)]
  | succ n ih =>
    rw [copyStep (show n < FIELD_ELEMENTS_PER_CELL from bound),put]
    simp only [Vector.getElem_set]
    change (if ci * 64 + n = k then Factor.coeff cell n else (copy acc ci cell valid n)[k]) = _
    split
    · rw [if_pos (by omega),show k - 64 * ci = n by omega]
    · rw [ih (by omega)]
      split <;> split <;> first | rfl | omega

theorem scatterValue (ok : ci < CELLS_PER_EXT_BLOB) (k : Nat) (lt : k < FIELD_ELEMENTS_PER_EXT_BLOB) :
    (scatter acc (ci,cell))[k] =
      if 64 * ci ≤ k ∧ k < 64 * ci + 64 then Factor.coeff cell (k - 64 * ci) else acc[k] := by
  have full : scatter acc (ci,cell) = copy acc ci cell ok 64 := by
    have eq : (Array.finRange FIELD_ELEMENTS_PER_CELL).extract 0 64 =
        Array.finRange FIELD_ELEMENTS_PER_CELL := by
      rw [show 64 = FIELD_ELEMENTS_PER_CELL from rfl]
      simp
    simp only [scatter,dif_pos ok,copy,eq]
  rw [full,copyValue (by decide)]

#print axioms copyZero
#print axioms copyStep
#print axioms copyValue
#print axioms scatterValue
end Pipeline
end Crypto.Kzg.RecoverCellsAndKzgProofs
