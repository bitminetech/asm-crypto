import Reference.KzgInterpolate
import Reference.KzgFrAdd
import Proofs.KzgBatchImages.ArrayLengths
import Proofs.KzgFrInverse.Scalar
import EthLib.Cryptography.Proofs.Bls.Fr

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.VerifyCellKzgProofBatch

open EthLib.Cryptography.Kzg (addPolynomialcoeff multiplyPolynomialcoeff
  interpolateCosetEvals CosetEvals KzgError)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue)

private theorem zero_term (a : Array Fr) (len : a.size = 64) :
    addPolynomialcoeff #[Fr.zero] a = a := by
  rw [addPolynomialcoeff, if_neg (by simp [len])]
  apply Array.ext
  · simp
  intro i hi ha
  simp only [Array.getElem_ofFn]
  split
  · rename_i h
    have z : i = 0 := by simp at h; omega
    subst i
    simp [Fr.add_zero]
  · exact Fr.add_zero _

theorem scalar_product (a : Array Fr) (p : Fr) (len : a.size = 64) :
    multiplyPolynomialcoeff #[p] a = .ok (a.map (· * p)) := by
  rw [multiplyPolynomialcoeff, if_neg (by rw [len]; change ¬ 1 + 64 > 8192; decide)]
  change Except.ok (addPolynomialcoeff #[Fr.zero] (#[] ++ a.map (· * p))) = _
  rw [Array.empty_append, zero_term _ (by simpa using len)]

def accumulate (sum a : Array Fr) (p : Fr) :=
  Array.zipWith (fun old x => old + x * p) sum a

theorem add_scaled (sum a : Array Fr) (p : Fr) (width : sum.size = 64) (len : a.size = 64) :
    addPolynomialcoeff sum (a.map (· * p)) = accumulate sum a p := by
  rw [addPolynomialcoeff, if_pos (by simp [len, width])]
  unfold accumulate
  apply Array.ext
  · simp [width,len]
  intro i hi ha
  have h : i < (a.map (· * p)).size := by simp [len]; simpa [width] using hi
  simp only [Array.getElem_ofFn, dif_pos h, Array.getElem_map, Array.getElem_zipWith]
  rfl

def interpolateStep (sum : Array Fr) (h : Fr) (es : CosetEvals) (p : Fr) :
    Except KzgError (Array Fr) := do
  let coefficients ← interpolateCosetEvals h es
  let scaled ← multiplyPolynomialcoeff #[p] coefficients
  return addPolynomialcoeff sum scaled

theorem step (sum a : Array Fr) (h : Fr) (es : CosetEvals) (p : Fr)
    (interp : interpolateCosetEvals h es = .ok a) (width : sum.size = 64) (len : a.size = 64) :
    interpolateStep sum h es p = .ok (accumulate sum a p) ∧ (accumulate sum a p).size = 64 := by
  simp only [interpolateStep, interp, Bind.bind, Except.bind, scalar_product a p len,
    add_scaled sum a p width len, pure, Except.pure, true_and]
  simp [accumulate, width, len]

theorem call_interpolate (a : Array Fr) (h : Fr) (es : CosetEvals)
    (interp : interpolateCosetEvals h es = .ok a) :
    Interpolate.reference (es.toList.map encodeValue) (encodeValue h) =
      .ok (a.toList.map encodeValue) := by
  simp [Interpolate.reference, Function.comp_def, decode_encodeValue, interp, Except.map]

open BatchImages.ArrayLengths (fft_size shift_size parsed_size)
open EthLib.Cryptography.Kzg (Cell cellToCosetEvals bytesToBlsFields)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)

theorem cell_width (cell : Cell) (es : CosetEvals) (ok : cellToCosetEvals cell = .ok es) :
    es.size = 64 := by
  unfold cellToCosetEvals bytesToBlsFields at ok
  rw [parsed_size _ es ok, Array.size_finRange]
  rfl

theorem interpolated (es : CosetEvals) (h : Fr) (width : es.size = 64) :
    ∃ a, interpolateCosetEvals h es = .ok a ∧ a.size = 64 := by
  have len : es.size = EthLib.Cryptography.Kzg.Constants.FIELD_ELEMENTS_PER_CELL := width
  rw [interpolateCosetEvals, if_neg (not_not.mpr len)]
  refine ⟨_, rfl, ?_⟩
  simp only [shift_size, fft_size, bitReversalPermutation, Array.size_ofFn, width]

open EthLib.Base.ByteOrder (toLE ofLE ofLE_toLE)
open FrInverse (encode_mul encoded_canonical modulus_agrees)

private theorem read_residue (a : Fr) : ofLE (toLE 32 (encodeValue a)) = encodeValue a := by
  rw [ofLE_toLE, Nat.mod_eq_of_lt (Nat.lt_trans (encoded_canonical a) (by decide))]

/-- The field multiplication and addition calls in one iteration of the inner loop. -/
theorem scalar_calls (old x p : Fr) :
    let product := FrMul.referenceBytes (toLE 32 (encodeValue x)) (toLE 32 (encodeValue p))
    FrAdd.referenceBytes (toLE 32 (encodeValue old)) product = toLE 32 (encodeValue (old + x * p)) := by
  dsimp only [FrMul.referenceBytes]
  rw [read_residue, read_residue, encode_mul]
  unfold FrAdd.referenceBytes
  rw [FrAdd.reference_modular _ _ (by rw [read_residue]; apply encoded_canonical)
    (by rw [read_residue]; apply encoded_canonical), read_residue, read_residue]
  simp only [encodeValue, Fr.val_add, modulus_agrees, Nat.mod_mul_mod, Nat.add_mul,
    Nat.mod_add_mod, Nat.add_mod_mod]

#print axioms cell_width
#print axioms interpolated
#print axioms scalar_calls
#print axioms scalar_product
#print axioms add_scaled
#print axioms step
#print axioms call_interpolate
end Crypto.Kzg.VerifyCellKzgProofBatch
