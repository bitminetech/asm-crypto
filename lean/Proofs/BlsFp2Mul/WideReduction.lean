import Proofs.BlsFp2Mul.Karatsuba
import Proofs.BlsFpMul.Montgomery

namespace Crypto.BlsFp2Mul

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radix wordRadix radixInverse correctionWord step fold_equation referenceValue)

def redcStep (t : Nat) : Nat := step 0 t 0

def redcWide (t : Nat) : Nat := (List.replicate 6 0).foldl (step 0) t

private theorem redc_equation (t : Nat) :
    ∃ q < radix, radix * redcWide t = t + modulus * q := by
  obtain ⟨q, small, equal⟩ := fold_equation 0 t (List.replicate 6 0)
  refine ⟨q, ?_, ?_⟩
  · simpa only [List.length_replicate] using small
  · simpa only [List.length_replicate, Nat.zero_mul, Nat.add_zero, redcWide] using equal

theorem redc_bound (t : Nat) (small : t < 2 * modulus * modulus) :
    redcWide t < 2 * modulus := by
  obtain ⟨q, qBound, eq⟩ := redc_equation t
  have modulusBound : 2 * modulus < radix := by decide +kernel
  have tLe : t < radix * modulus := small.trans
    (Nat.mul_lt_mul_of_pos_right modulusBound (by decide))
  have qLe : modulus * q < radix * modulus := by
    rw [Nat.mul_comm radix modulus]
    exact Nat.mul_lt_mul_of_pos_left qBound (by decide)
  apply Nat.lt_of_mul_lt_mul_left (a := radix)
  rw [eq, Nat.mul_left_comm radix 2]
  omega

theorem redc_scaled (t : Nat) : redcWide t % modulus = t * radixInverse % modulus := by
  obtain ⟨q, _, eq⟩ := redc_equation t
  have congr : radix * redcWide t ≡ t [MOD modulus] := by
    rw [eq]
    simp [Nat.ModEq, Nat.mul_comm modulus q]
  have inverse : radixInverse * radix ≡ 1 [MOD modulus] := by decide +kernel
  have left := inverse.mul_right (redcWide t)
  have right := congr.mul_left radixInverse
  rw [Nat.one_mul] at left
  rw [← Nat.mul_assoc] at right
  simpa only [Nat.ModEq, Nat.mul_comm radixInverse t] using left.symm.trans right

def finishWide (t : Nat) : Nat :=
  let q := redcWide t
  if q < modulus then q else q - modulus

theorem finish_wide (t : Nat) (small : t < 2 * modulus * modulus) :
    finishWide t = t * radixInverse % modulus := by
  have bounded := redc_bound t small
  rw [← redc_scaled]
  unfold finishWide
  by_cases below : redcWide t < modulus
  · rw [if_pos below, Nat.mod_eq_of_lt below]
  · rw [if_neg below, Nat.mod_eq_sub_mod (Nat.le_of_not_gt below), Nat.mod_eq_of_lt (by omega)]

def realWide (a0 a1 b0 b1 : Nat) : Nat :=
  if a1 * b1 ≤ a0 * b0 then a0 * b0 - a1 * b1
  else a0 * b0 + modulus * modulus - a1 * b1

def imaginaryWide (a0 a1 b0 b1 : Nat) : Nat :=
  (a0 + a1) * (b0 + b1) - a0 * b0 - a1 * b1

theorem imaginary_exact (a0 a1 b0 b1 : Nat) :
    imaginaryWide a0 a1 b0 b1 = a0 * b1 + a1 * b0 := by
  have expand : (a0 + a1) * (b0 + b1) = a0 * b0 + a1 * b1 + (a0 * b1 + a1 * b0) := by ring
  unfold imaginaryWide
  omega

theorem wide_reference (a0 a1 b0 b1 : Nat)
    (ha0 : a0 < modulus) (ha1 : a1 < modulus) (hb0 : b0 < modulus) (hb1 : b1 < modulus) :
    finishWide (realWide a0 a1 b0 b1) = subtract (referenceValue a0 b0) (referenceValue a1 b1) ∧
    finishWide (imaginaryWide a0 a1 b0 b1) = add (referenceValue a0 b1) (referenceValue a1 b0) := by
  have p0 := Nat.mul_lt_mul_of_lt_of_lt ha0 hb0
  have p1 := Nat.mul_lt_mul_of_lt_of_lt ha1 hb1
  have p2 := Nat.mul_lt_mul_of_lt_of_lt ha0 hb1
  have p3 := Nat.mul_lt_mul_of_lt_of_lt ha1 hb0
  have realBound : realWide a0 a1 b0 b1 < 2 * modulus * modulus := by
    unfold realWide
    rw [Nat.mul_assoc]
    split <;> omega
  have imaginaryBound : imaginaryWide a0 a1 b0 b1 < 2 * modulus * modulus := by
    rw [imaginary_exact, Nat.mul_assoc]
    omega
  rw [finish_wide _ realBound, finish_wide _ imaginaryBound, imaginary_exact]
  constructor
  · let c0 := referenceValue a0 b0
    let c1 := referenceValue a1 b1
    have congr : realWide a0 a1 b0 b1 + a1 * b1 ≡ a0 * b0 [MOD modulus] := by
      unfold realWide
      split
      · rw [Nat.sub_add_cancel ‹a1 * b1 ≤ a0 * b0›]
      · rw [Nat.sub_add_cancel (by omega : a1 * b1 ≤ a0 * b0 + modulus * modulus)]
        simp [Nat.ModEq]
    have scaled : (realWide a0 a1 b0 b1 * radixInverse % modulus) + c1 ≡ c0 [MOD modulus] := by
      have m := congr.mul_right radixInverse
      rw [Nat.add_mul] at m
      exact ((Nat.mod_modEq _ _).add (multiply_modular a1 b1)).trans
        (m.trans (multiply_modular a0 b0).symm)
    have difference := subtract_modular c0 c1 (multiply_bound a1 b1)
    have cancel := Nat.ModEq.add_right_cancel' c1 (scaled.trans difference.symm)
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < modulus))).symm.trans
      (cancel.trans (Nat.mod_eq_of_lt (subtract_bound c0 c1)))
  · unfold add
    rw [Nat.add_mul]
    exact ((multiply_modular a0 b1).add (multiply_modular a1 b0)).symm

end Crypto.BlsFp2Mul
