import Reference.BlsFpPow
import EthLib.Cryptography.Proofs.Bls.FpZMod
import Mathlib.FieldTheory.Finite.Basic

namespace Crypto.BlsFpInverse

open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp)

/-- The byte interface uses the ABI's canonical Montgomery representation. -/
def reference (input : FieldElement) : FieldElement :=
  toLE 48 (fromFp (toFp (ofLE input)).inverse)

def exponent : FieldElement :=
  toLE 48 (Fp.modulus - 2)

theorem pow_eq_inverse (a : Fp) : a.powNat (Fp.modulus - 2) = a.inverse := by
  apply (Fp.toZMod).injective
  rw [Fp.toZMod_powNat, Fp.toZMod_inverse]
  let x := Fp.toZMod a
  change x ^ (Fp.modulus - 2) = x⁻¹
  have gt : 2 < Fp.modulus := by decide
  by_cases zero : x = 0
  · rw [zero, zero_pow (by omega), inv_zero]
  · apply mul_right_cancel₀ zero
    rw [← pow_succ, show Fp.modulus - 2 + 1 = Fp.modulus - 1 by omega,
      ZMod.pow_card_sub_one_eq_one zero, inv_mul_cancel₀ zero]

theorem power_reference (input : FieldElement) :
    Crypto.BlsFpPow.reference input exponent = reference input := by
  have exponentValue : Crypto.BlsFpPow.exponentValue exponent = Fp.modulus - 2 := by
    rw [Crypto.BlsFpPow.exponentValue, exponent, EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt (by decide)
  simp only [Crypto.BlsFpPow.reference, exponentValue, pow_eq_inverse, reference]

end Crypto.BlsFpInverse
