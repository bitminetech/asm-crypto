import Reference.BlsFpPow
import Mathlib.Tactic.Ring

namespace Crypto.BlsFpPow

open Crypto.BlsFpNeg (FieldElement)
open EthLib.Base.ByteOrder (ofLE_lt)

theorem exponent_fits (e : FieldElement) : exponentValue e < 16 ^ 96 := by
  change EthLib.Base.ByteOrder.ofLE e < 16 ^ 96
  exact ofLE_lt e

def digit (e i : Nat) : Nat := e / 16 ^ i % 16

def digitsFromHigh (e : Nat) : Nat → List Nat
  | 0 => []
  | count + 1 => digit e count :: digitsFromHigh e count

def appendDigit (accumulator next : Nat) : Nat := accumulator * 16 + next

theorem digit_bound (e i : Nat) : digit e i < 16 := Nat.mod_lt _ (by decide)

private theorem split_digit (e i : Nat) :
    e % 16 ^ (i + 1) = e % 16 ^ i + 16 ^ i * digit e i := by
  have low : e % 16 ^ (i + 1) % 16 ^ i = e % 16 ^ i :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 16 (Nat.le_succ i))
  have high : e % 16 ^ (i + 1) / 16 ^ i = digit e i := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
    rfl
  have value := Nat.mod_add_div (e % 16 ^ (i + 1)) (16 ^ i)
  rw [low, high] at value
  exact value.symm

theorem fold_digits (e count initial : Nat) :
    (digitsFromHigh e count).foldl appendDigit initial = initial * 16 ^ count + e % 16 ^ count := by
  induction count generalizing initial with
  | zero => simp [digitsFromHigh, Nat.mod_one]
  | succ count ih =>
    rw [digitsFromHigh, List.foldl_cons, ih, split_digit, appendDigit, Nat.pow_succ]
    ring

/-- Number of base-16 digits through the greatest nonzero digit. -/
def rounds (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if digit e n = 0 then rounds e n else n + 1

theorem rounds_le (e n : Nat) : rounds e n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds]
    split
    · exact ih.trans (Nat.le_succ n)
    · exact Nat.le_refl _

theorem rounds_value (e n : Nat) : e % 16 ^ (rounds e n) = e % 16 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds]
    split
    · rename_i zero
      rw [ih, split_digit, zero, Nat.mul_zero, Nat.add_zero]
    · rfl

theorem scanned_digits (e : Nat) (fits : e < 16 ^ 96) :
    (digitsFromHigh e (rounds e 96)).foldl appendDigit 0 = e := by
  rw [fold_digits, Nat.zero_mul, Nat.zero_add, rounds_value, Nat.mod_eq_of_lt fits]

end Crypto.BlsFpPow
