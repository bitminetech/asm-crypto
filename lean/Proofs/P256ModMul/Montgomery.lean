import Reference.P256ModMul
import Proofs.KzgFrMul.Montgomery
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic

namespace Crypto.P256.ModMul

open Crypto.Kzg.FrMul (encoded)

structure Modulus (m negInverse : Nat) : Prop where
  positive : 0 < m
  negativeInverse : negInverse * m ≡ wordRadix - 1 [MOD wordRadix]

def correctionWord (negInverse sum : Nat) : Nat := ((sum % wordRadix) * negInverse) % wordRadix

def step (m negInverse a current digit : Nat) : Nat :=
  let sum := current + a * digit
  (sum + correctionWord negInverse sum * m) / wordRadix

private theorem add_inverse (m negInverse : Nat) (h : Modulus m negInverse) :
    wordRadix ∣ 1 + negInverse * m := by
  have eq := h.negativeInverse.add_left 1
  have one : 1 + (wordRadix - 1) = wordRadix := by decide
  rw [one] at eq
  apply Nat.dvd_of_mod_eq_zero
  exact eq.trans (show wordRadix ≡ 0 [MOD wordRadix] by simp [Nat.ModEq])

private theorem cancels (m negInverse sum : Nat) (h : Modulus m negInverse) :
    wordRadix ∣ sum + correctionWord negInverse sum * m := by
  have q : correctionWord negInverse sum ≡ sum * negInverse [MOD wordRadix] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)
  have product : correctionWord negInverse sum * m ≡ sum * (negInverse * m) [MOD wordRadix] :=
    by simpa only [Nat.mul_assoc] using q.mul_right m
  have eq := product.add_left sum
  have scaled : sum + sum * (negInverse * m) = sum * (1 + negInverse * m) := by ring
  rw [scaled] at eq
  exact Nat.dvd_of_mod_eq_zero (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (add_inverse m negInverse h) sum)))

theorem step_equation (m negInverse a current digit : Nat) (h : Modulus m negInverse) :
    wordRadix * step m negInverse a current digit =
      current + a * digit + correctionWord negInverse (current + a * digit) * m :=
  Nat.mul_div_cancel' (cancels m negInverse (current + a * digit) h)

/-- Unrolling the loop produces a scaled ordinary product and a modulus multiple. -/
theorem fold_equation (m negInverse a current : Nat) (h : Modulus m negInverse) (digits : List Nat) :
    ∃ q < wordRadix ^ digits.length,
      wordRadix ^ digits.length * digits.foldl (step m negInverse a) current =
        current + a * encoded digits + m * q := by
  induction digits generalizing current with
  | nil => exact ⟨0, by decide, by simp [encoded]⟩
  | cons digit tail ih =>
    let word := correctionWord negInverse (current + a * digit)
    obtain ⟨q, small, equation⟩ := ih (step m negInverse a current digit)
    have wordSmall : word < wordRadix := Nat.mod_lt _ (by decide)
    refine ⟨word + wordRadix * q, ?_, ?_⟩
    · change word + wordRadix * q < wordRadix ^ (tail.length + 1)
      calc
        _ < wordRadix + wordRadix * q := Nat.add_lt_add_right wordSmall _
        _ = wordRadix * (q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ wordRadix * wordRadix ^ tail.length := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt small)
        _ = wordRadix ^ tail.length * wordRadix := Nat.mul_comm _ _
        _ = wordRadix ^ (tail.length + 1) := (Nat.pow_succ ..).symm
    · simp only [List.length_cons, Nat.pow_succ, List.foldl_cons, encoded]
      calc
        wordRadix ^ tail.length * wordRadix * tail.foldl (step m negInverse a) (step m negInverse a current digit) =
            wordRadix * (wordRadix ^ tail.length * tail.foldl (step m negInverse a) (step m negInverse a current digit)) := by ring
        _ = wordRadix * (step m negInverse a current digit + a * encoded tail + m * q) := by rw [equation]
        _ = current + a * (digit + wordRadix * encoded tail) + m * (word + wordRadix * q) := by
          rw [Nat.mul_add, Nat.mul_add, step_equation _ _ _ _ _ h]
          change current + a * digit + word * m + wordRadix * (a * encoded tail) + wordRadix * (m * q) = _
          ring

theorem accumulation_bound (m negInverse a : Nat) (h : Modulus m negInverse) (digits : List Nat)
    (left : a < radix) (valid : ∀ d ∈ digits, d < wordRadix) :
    digits.foldl (step m negInverse a) 0 < radix + m := by
  obtain ⟨q, beforeRadix, equation⟩ := fold_equation m negInverse a 0 h digits
  simp only [Nat.zero_add] at equation
  have wordBound := Crypto.Kzg.FrMul.encoded_lt digits valid
  have product : a * encoded digits < wordRadix ^ digits.length * radix := by
    rw [Nat.mul_comm (wordRadix ^ digits.length) radix]
    exact Nat.mul_lt_mul_of_lt_of_lt left wordBound
  have correction : m * q < wordRadix ^ digits.length * m := by
    rw [Nat.mul_comm (wordRadix ^ digits.length) m]
    exact Nat.mul_lt_mul_of_pos_left beforeRadix h.positive
  apply Nat.lt_of_mul_lt_mul_left (a := wordRadix ^ digits.length)
  rw [equation, Nat.mul_add]
  exact Nat.add_lt_add product correction

theorem accumulation_reduced_bound (m negInverse a : Nat) (h : Modulus m negInverse)
    (digits : List Nat) (size : digits.length = 4) (left : a < radix) (right : encoded digits < m) :
    digits.foldl (step m negInverse a) 0 < 2 * m := by
  let t := digits.foldl (step m negInverse a) 0
  obtain ⟨q, bounded, equation⟩ := fold_equation m negInverse a 0 h digits
  simp only [size, Nat.zero_add] at bounded equation
  have product : a * encoded digits < radix * m :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt left)).trans_lt (Nat.mul_lt_mul_of_pos_left right (by decide))
  have multiple : m * q < radix * m := by
    rw [Nat.mul_comm radix m]
    exact Nat.mul_lt_mul_of_pos_left bounded h.positive
  apply Nat.lt_of_mul_lt_mul_left (a := radix)
  rw [show radix * t = a * encoded digits + m * q from equation, Nat.mul_left_comm]
  omega

private theorem radix_coprime (m negInverse : Nat) (h : Modulus m negInverse) : Nat.Coprime radix m := by
  have a := Nat.dvd_trans (Nat.gcd_dvd_left wordRadix m) (add_inverse m negInverse h)
  have b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right wordRadix m) negInverse
  have one : Nat.gcd wordRadix m ∣ 1 := by
    have diff := Nat.dvd_sub a b
    rwa [Nat.add_sub_cancel] at diff
  exact (Nat.coprime_pow_left_iff (n := 4) (by decide) wordRadix m).2 (Nat.dvd_one.mp one)

/-- A valid Montgomery reduction record determines a modulus coprime to its radix. -/
theorem Modulus.coprime_radix {m negInverse : Nat} (h : Modulus m negInverse) : Nat.Coprime radix m :=
  radix_coprime m negInverse h

/-- The bounded loop result, after its final subtraction, equals ordinary Montgomery multiplication. -/
theorem reduce (m negInverse a : Nat) (h : Modulus m negInverse)
    (digits : List Nat) (size : digits.length = 4) (left : a < radix) (right : encoded digits < m) :
    let t := digits.foldl (step m negInverse a) 0
    (if t < m then t else t - m) = referenceValue m a (encoded digits) := by
  let b := encoded digits
  let t := digits.foldl (step m negInverse a) 0
  obtain ⟨q, _, equation⟩ := fold_equation m negInverse a 0 h digits
  simp only [size, Nat.zero_add] at equation
  have small : t < 2 * m := accumulation_reduced_bound m negInverse a h digits size left right
  have inverseEq := Nat.gcd_eq_gcd_ab radix m
  rw [show Nat.gcd radix m = 1 from radix_coprime m negInverse h] at inverseEq
  have inverse : (radix : Int) * radix.gcdA m ≡ 1 [ZMOD m] := by
    have eq : (radix : Int) * radix.gcdA m + (m : Int) * radix.gcdB m = (1 : Int) :=
      by exact_mod_cast inverseEq.symm
    have scaled : (radix : Int) * radix.gcdA m + (m : Int) * radix.gcdB m ≡ 1 [ZMOD m] := by
      rw [eq]
    exact Int.add_modulus_mul_modEq_iff.mp scaled
  have congruence : (radix : Int) * (t : Int) ≡ (a : Int) * (b : Int) [ZMOD m] := by
    have exactEquation : (radix : Int) * (t : Int) = (a : Int) * (b : Int) + (m : Int) * (q : Int) := by
      exact_mod_cast equation
    rw [exactEquation, Int.add_modulus_mul_modEq_iff]
  have value : t % m = referenceValue m a b := by
    have scaled := inverse.mul_right (t : Int)
    have product := congruence.mul_left (radix.gcdA m)
    rw [Int.one_mul] at scaled
    rw [show radix.gcdA m * ((radix : Int) * (t : Int)) = ((radix : Int) * radix.gcdA m) * (t : Int) by ring] at product
    have relation := scaled.symm.trans product
    unfold referenceValue
    rw [show (a : Int) * (b : Int) * radix.gcdA m = radix.gcdA m * ((a : Int) * (b : Int)) by ring,
      ← relation, ← Int.natCast_emod, Int.toNat_natCast]
  change (if t < m then t else t - m) = referenceValue m a b
  rw [← value]
  by_cases below : t < m
  · rw [if_pos below, Nat.mod_eq_of_lt below]
  · rw [if_neg below, Nat.mod_eq_sub_mod (Nat.le_of_not_gt below), Nat.mod_eq_of_lt (by omega)]

end Crypto.P256.ModMul
