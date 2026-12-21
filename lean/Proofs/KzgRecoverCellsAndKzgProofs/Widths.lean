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

open private coset_size inverse_size from Proofs.KzgRecoverCellsAndKzgProofs.Result

variable (v : Input) (cells : Array CosetEvals)

theorem extendedSize : (extended v cells).size = 8192 := by
  rw [extended,bitReversalPermutation,Array.size_ofFn,Vector.size_toArray]
  rfl

theorem zeroSize : (zeroCoeff v).size = 8192 := by
  rw [zeroCoeff,Vanishing.polynomial,Vanishing.expand,Array.size_ofFn]
  rfl

theorem evalSize : (zeroEval v).size = 8192 := by
  rw [zeroEval,fft_size,zeroSize]

theorem timesSize : (times v cells).size = 8192 := by
  rw [times,Array.size_zipWith,evalSize,extendedSize]
  rfl

theorem numeratorSize : (numerator v cells).size = 8192 := by
  rw [numerator,fft_size,timesSize]

theorem shiftedSize : (shifted v cells).size = 8192 := by
  rw [shifted,coset_size,numeratorSize]

theorem denominatorSize : (denominator v).size = 8192 := by
  rw [denominator,coset_size,zeroSize]

theorem inverseSize : (inverse v).size = 8192 := by
  rw [inverse,inverse_size,denominatorSize]

theorem quotientSize : (quotient v cells).size = 8192 := by
  rw [quotient,Array.size_zipWith,shiftedSize,inverseSize]
  rfl

theorem restoredSize : (restored v cells).size = 8192 := by
  rw [restored,coset_size,quotientSize]

theorem extract (coeff : Vector Fr 4096)
    (values : ∀ i : Fin 4096, coeff[i] = (restored v cells)[i.val]'(by rw [restoredSize]; omega)) :
    (restored v cells).extract 0 FIELD_ELEMENTS_PER_BLOB = coeff.toArray := by
  apply Array.ext
  · rw [Array.size_extract,restoredSize,Vector.size_toArray]; rfl
  · intro i _ lt
    rw [Vector.size_toArray] at lt
    simp only [Array.getElem_extract,Nat.zero_add]
    exact (values ⟨i,lt⟩).symm

#print axioms extendedSize
#print axioms zeroSize
#print axioms evalSize
#print axioms timesSize
#print axioms numeratorSize
#print axioms shiftedSize
#print axioms denominatorSize
#print axioms inverseSize
#print axioms quotientSize
#print axioms restoredSize
#print axioms extract
end Pipeline
end Crypto.Kzg.RecoverCellsAndKzgProofs
