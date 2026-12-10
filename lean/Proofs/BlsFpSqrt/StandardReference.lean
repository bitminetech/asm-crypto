import Models.BlsFpSqrtStandardImage
import Reference.BlsFpSqrt
import Reference.BlsFpPow

namespace Crypto.BlsFpSqrt.Standard

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fp)

def fixedExponent : FieldElement := ⟨exponentBytes, by decide⟩

theorem exponent_value : ofLE fixedExponent = Crypto.BlsFpSqrt.exponent := by
  decide +kernel

theorem pow_candidate (a : FieldElement) :
    Crypto.BlsFpPow.reference a fixedExponent =
      toLE 48 (fromFp (Fp.powNat (toFp (ofLE a)) Crypto.BlsFpSqrt.exponent)) := by
  simp only [Crypto.BlsFpPow.reference, Crypto.BlsFpPow.exponentValue, exponent_value]

theorem pow_candidate_value (a : FieldElement) :
    ofLE (Crypto.BlsFpPow.reference a fixedExponent) =
      fromFp (Fp.powNat (toFp (ofLE a)) Crypto.BlsFpSqrt.exponent) := by
  rw [pow_candidate, ofLE_toLE, Nat.mod_eq_of_lt]
  exact (Crypto.BlsFpSqrt.fromFp_canonical _).trans (by decide : modulus < 2 ^ (8 * 48))

theorem sqrt_choice (a : FieldElement) (canonical : ofLE a < modulus) :
    Crypto.BlsFpSqrt.reference (ofLE a) =
      if fromFp ((Fp.powNat (toFp (ofLE a)) Crypto.BlsFpSqrt.exponent) *
          (Fp.powNat (toFp (ofLE a)) Crypto.BlsFpSqrt.exponent)) = ofLE a
      then some (ofLE (Crypto.BlsFpPow.reference a fixedExponent)) else none := by
  rw [pow_candidate_value]
  exact Crypto.BlsFpSqrt.reference_of_candidate _ canonical

end Crypto.BlsFpSqrt.Standard
