import Proofs.BlsFp12Frobenius.Table
import Proofs.BlsFp12Mul.Values

namespace Crypto.BlsFp12Frobenius

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.BlsFpMul (referenceValue radixInverse)
open Crypto.BlsFp6Mul (toFp2 fromFp2 fromFp fp2_mul product)
open Crypto.BlsFp12Conjugate (Element Value)
open Crypto.BlsFp12Mul (toFp12 fromFp12)
open EthLib.Cryptography.Bls (Fp Fp2 Fp12)
open EthLib.Cryptography.Montgomery (Limbs subLimbs subLimbs_spec)

set_option exponentiation.threshold 512
set_option maxRecDepth 13000
set_option maxHeartbeats 3500000

def fieldLane (a : Fp12) : Fin 6 → Fp2
  | 0 => a.c0.c0
  | 1 => a.c0.c1
  | 2 => a.c0.c2
  | 3 => a.c1.c0
  | 4 => a.c1.c1
  | 5 => a.c1.c2

def valueLane (a : Value) : Fin 6 → Nat × Nat
  | 0 => a.1.1
  | 1 => a.1.2.1
  | 2 => a.1.2.2
  | 3 => a.2.1
  | 4 => a.2.2.1
  | 5 => a.2.2.2

theorem valueLane_injective (a b : Value) (equal : ∀ i, valueLane a i = valueLane b i) : a = b := by
  rcases a with ⟨⟨a0, a1, a2⟩, ⟨a3, a4, a5⟩⟩
  rcases b with ⟨⟨b0, b1, b2⟩, ⟨b3, b4, b5⟩⟩
  have e0 : a0 = b0 := equal 0
  have e1 : a1 = b1 := equal 1
  have e2 : a2 = b2 := equal 2
  have e3 : a3 = b3 := equal 3
  have e4 : a4 = b4 := equal 4
  have e5 : a5 = b5 := equal 5
  rw [e0, e1, e2, e3, e4, e5]

def conjugatePair (a : Nat × Nat) : Nat × Nat := (a.1, (modulus - a.2) % modulus)

theorem negate_value (a : Fp) : fromFp (-a) = (modulus - fromFp a) % modulus := by
  change Limbs.val (subLimbs Fp.params Fp.zero.limbs a.limbs) = _
  rw [subLimbs_spec Fp.params Fp.zero.lt a.lt]
  have zero : Limbs.val Fp.zero.limbs = 0 := by decide +kernel
  rw [zero]
  rfl

theorem conjugate_reference (a : Fp2) : fromFp2 a.conjugate = conjugatePair (fromFp2 a) := by
  change (fromFp a.c0, fromFp (-a.c1)) = _
  rw [negate_value]
  rfl

theorem conjugate_words (a : Coefficients) (reduced : a.canonical) :
    (⟨a.c0, Crypto.BlsFpNeg.negateWords a.c1⟩ : Coefficients).values = conjugatePair a.values := by
  have h := Crypto.BlsFpNeg.negateWords_reference a.c1 reduced.2
  unfold Crypto.BlsFpNeg.Result Crypto.BlsFpNeg.reference at h
  simp only [ofLE_words] at h
  exact congrArg (Prod.mk a.c0.value) h

private theorem scalar_one (x : Nat) (canonical : x < modulus) : referenceValue x onePair.1 = x := by
  have inverse : (onePair.1 * radixInverse) % modulus = 1 := by decide +kernel
  unfold referenceValue
  rw [Nat.mul_assoc, Nat.mul_mod, inverse, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt canonical]

theorem product_one (v : Nat × Nat) (ha : v.1 < modulus) (hb : v.2 < modulus) :
    product v onePair = v := by
  unfold product
  have zero (n : Nat) : referenceValue n onePair.2 = 0 := by simp [referenceValue, onePair]
  rw [scalar_one _ ha, scalar_one _ hb, zero, zero]
  apply Prod.ext
  · simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · simpa only [Nat.zero_add] using Nat.mod_eq_of_lt hb

theorem lane_to_value (a : Fp12) (i : Fin 6) :
    valueLane (fromFp12 a) i = fromFp2 (fieldLane a i) := by
  fin_cases i <;> rfl

theorem lane_frobenius (a : Fp12) (i : Fin 6) :
    fromFp2 (fieldLane (Fp12.frobenius a) i) =
      product (conjugatePair (fromFp2 (fieldLane a i))) (table (degree i)).values := by
  rcases i with ⟨i, fits⟩
  match i with
  | 0 =>
    change fromFp2 a.c0.c0.conjugate = product (conjugatePair (fromFp2 a.c0.c0)) (table 0).values
    rw [← powers_encoded 0]
    change fromFp2 a.c0.c0.conjugate = product (conjugatePair (fromFp2 a.c0.c0))
      (fromFp2 (EthLib.Cryptography.Fp2.one : Fp2))
    rw [one_encoded, conjugate_reference, product_one]
    · exact a.c0.c0.c0.lt
    · exact Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  | 1 | 2 | 3 | 4 | 5 =>
    rw [← powers_encoded]
    simp only [fieldLane, degree, Fp12.frobenius, basisPowers, gamma, fp2_mul, conjugate_reference]
  | n+6 => omega

theorem lane_reference (a : Element) (i : Fin 6) :
    valueLane (reference a) i =
      product (conjugatePair (fromFp2 (fieldLane (toFp12 a) i))) (table (degree i)).values := by
  rw [reference, lane_to_value, lane_frobenius]

end Crypto.BlsFp12Frobenius
