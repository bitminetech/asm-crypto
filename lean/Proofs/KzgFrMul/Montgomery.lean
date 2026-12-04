import Reference.KzgFrMul
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace Crypto.Kzg.FrMul

open Crypto.Kzg.FrSub (modulus)

abbrev wordRadix : Nat := 2 ^ 64
abbrev radix : Nat := wordRadix ^ 4

def negInverse : Nat := 0xfffffffeffffffff

def correctionWord (sum : Nat) : Nat := ((sum % wordRadix) * negInverse) % wordRadix

def step (a current digit : Nat) : Nat :=
  let sum := current + a * digit
  (sum + correctionWord sum * modulus) / wordRadix

def encoded : List Nat → Nat
  | [] => 0
  | digit :: tail => digit + wordRadix * encoded tail

private theorem cancels (sum : Nat) : wordRadix ∣ sum + correctionWord sum * modulus := by
  have inverse : negInverse * modulus ≡ wordRadix - 1 [MOD wordRadix] := by decide +kernel
  have q : correctionWord sum ≡ sum * negInverse [MOD wordRadix] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)
  have product : correctionWord sum * modulus ≡ sum * (wordRadix - 1) [MOD wordRadix] := by
    exact (q.mul_right _).trans (by simpa only [Nat.mul_assoc] using inverse.mul_left sum)
  have eq := product.add_left sum
  have same : sum + sum * (wordRadix - 1) = sum * wordRadix := by
    calc
      sum + sum * (wordRadix - 1) = sum * 1 + sum * (wordRadix - 1) := by simp only [Nat.mul_one]
      _ = sum * (1 + (wordRadix - 1)) := (Nat.mul_add ..).symm
      _ = sum * wordRadix := by congr 1
  rw [same] at eq
  exact Nat.dvd_of_mod_eq_zero (eq.trans (show sum * wordRadix ≡ 0 [MOD wordRadix] from by
    simp [Nat.ModEq]))

theorem step_equation (a current digit : Nat) :
    wordRadix * step a current digit = current + a * digit + correctionWord (current + a * digit) * modulus := by
  exact Nat.mul_div_cancel' (cancels (current + a * digit))

/-- Unrolling CIOS produces a scaled product plus one modulus multiple. -/
theorem fold_equation (a current : Nat) (digits : List Nat) :
    ∃ q < wordRadix ^ digits.length,
      wordRadix ^ digits.length * digits.foldl (step a) current = current + a * encoded digits + modulus * q := by
  induction digits generalizing current with
  | nil => exact ⟨0, by decide, by simp [encoded]⟩
  | cons digit tail ih =>
    let word := correctionWord (current + a * digit)
    obtain ⟨q, small, equation⟩ := ih (step a current digit)
    have wordSmall : word < wordRadix := Nat.mod_lt _ (by decide)
    have scale : wordRadix * (q + 1) ≤ wordRadix * wordRadix ^ tail.length :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt small)
    refine ⟨word + wordRadix * q, ?_, ?_⟩
    · change word + wordRadix * q < wordRadix ^ (tail.length + 1)
      calc
        _ < wordRadix + wordRadix * q := Nat.add_lt_add_right wordSmall _
        _ = wordRadix * (q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ wordRadix * wordRadix ^ tail.length := scale
        _ = wordRadix ^ tail.length * wordRadix := Nat.mul_comm _ _
        _ = wordRadix ^ (tail.length + 1) := (Nat.pow_succ ..).symm
    · simp only [List.length_cons, Nat.pow_succ, List.foldl_cons, encoded]
      calc
        wordRadix ^ tail.length * wordRadix * tail.foldl (step a) (step a current digit) =
            wordRadix * (wordRadix ^ tail.length * tail.foldl (step a) (step a current digit)) := by ring
        _ = wordRadix * (step a current digit + a * encoded tail + modulus * q) := by rw [equation]
        _ = current + a * (digit + wordRadix * encoded tail) + modulus * (word + wordRadix * q) := by
          rw [Nat.mul_add, Nat.mul_add, step_equation]
          change current + a * digit + word * modulus + wordRadix * (a * encoded tail) +
            wordRadix * (modulus * q) = _
          ring

theorem encoded_lt (digits : List Nat) (valid : ∀ d ∈ digits, d < wordRadix) :
    encoded digits < wordRadix ^ digits.length := by
  induction digits with
  | nil => decide +kernel
  | cons digit tail ih =>
    have first := valid digit (by simp)
    have rest := ih (fun d h => valid d (List.mem_cons_of_mem _ h))
    have next := Nat.mul_le_mul_left wordRadix (Nat.succ_le_of_lt rest)
    change digit + wordRadix * encoded tail < wordRadix ^ (tail.length + 1)
    calc
      _ < wordRadix + wordRadix * encoded tail := Nat.add_lt_add_right first _
      _ = wordRadix * (encoded tail + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ wordRadix * wordRadix ^ tail.length := next
      _ = wordRadix ^ tail.length * wordRadix := Nat.mul_comm _ _
      _ = wordRadix ^ (tail.length + 1) := (Nat.pow_succ ..).symm

/-- Bounds the accumulator after every prefix, including prefixes shorter than four words. -/
theorem accumulation_bound (a : Nat) (digits : List Nat) (left : a < radix)
    (valid : ∀ d ∈ digits, d < wordRadix) :
    digits.foldl (step a) 0 < radix + modulus := by
  obtain ⟨q, beforeRadix, equation⟩ := fold_equation a 0 digits
  simp only [Nat.zero_add] at equation
  have wordBound := encoded_lt digits valid
  have product : a * encoded digits < wordRadix ^ digits.length * radix := by
    rw [Nat.mul_comm (wordRadix ^ digits.length) radix]
    exact Nat.mul_lt_mul_of_lt_of_lt left wordBound
  have correction : modulus * q < wordRadix ^ digits.length * modulus := by
    rw [Nat.mul_comm (wordRadix ^ digits.length) modulus]
    exact Nat.mul_lt_mul_of_pos_left beforeRadix (by decide)
  apply Nat.lt_of_mul_lt_mul_left (a := wordRadix ^ digits.length)
  rw [equation, Nat.mul_add]
  exact Nat.add_lt_add product correction

theorem accumulation_reduced_bound (a : Nat) (digits : List Nat) (size : digits.length = 4)
    (left : a < radix) (right : encoded digits < modulus) :
    digits.foldl (step a) 0 < 2 * modulus := by
  let t := digits.foldl (step a) 0
  obtain ⟨q, bounded, equation⟩ := fold_equation a 0 digits
  simp only [size, Nat.zero_add] at bounded equation
  have product : a * encoded digits < radix * modulus :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt left)).trans_lt (Nat.mul_lt_mul_of_pos_left right (by decide))
  have multiple : modulus * q < radix * modulus := by
    rw [Nat.mul_comm radix modulus]
    exact Nat.mul_lt_mul_of_pos_left bounded (by decide)
  apply Nat.lt_of_mul_lt_mul_left (a := radix)
  rw [show radix * t = a * encoded digits + modulus * q from equation, Nat.mul_left_comm]
  omega

/-- The final conditional subtraction is sufficient even when the first input is not reduced. -/
theorem reduce (a : Nat) (digits : List Nat) (size : digits.length = 4)
    (left : a < radix) (right : encoded digits < modulus) :
    let t := digits.foldl (step a) 0
    (if t < modulus then t else t - modulus) = referenceValue a (encoded digits) := by
  let b := encoded digits
  let t := digits.foldl (step a) 0
  obtain ⟨q, qSmall, equation⟩ := fold_equation a 0 digits
  simp only [size, Nat.zero_add] at qSmall equation
  have small : t < 2 * modulus := accumulation_reduced_bound a digits size left right
  have inverse : radixInverse * radix ≡ 1 [MOD modulus] := by decide +kernel
  have congruence : radix * t ≡ a * b [MOD modulus] := by
    rw [show radix * t = a * b + modulus * q from equation]
    simp [Nat.ModEq, Nat.mul_comm modulus q]
  have value : t % modulus = referenceValue a b := by
    have leftMul := inverse.mul_right t
    have rightMul := congruence.mul_left radixInverse
    rw [Nat.one_mul] at leftMul
    rw [← Nat.mul_assoc] at rightMul
    have value := leftMul.symm.trans rightMul
    simpa only [Nat.ModEq, referenceValue, Nat.mul_comm radixInverse (a * b)] using value
  change (if t < modulus then t else t - modulus) = referenceValue a b
  rw [← value]
  by_cases below : t < modulus
  · rw [if_pos below, Nat.mod_eq_of_lt below]
  · rw [if_neg below, Nat.mod_eq_sub_mod (Nat.le_of_not_gt below), Nat.mod_eq_of_lt (by omega)]

end Crypto.Kzg.FrMul
