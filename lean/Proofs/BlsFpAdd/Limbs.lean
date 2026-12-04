import Reference.BlsFpAdd
import Proofs.BlsFpSub.Limbs

namespace Crypto.BlsFpAdd

open Crypto.X25519.Add (B)
open Crypto.BlsFpNeg (Words modulus modulusWords modulusWords_value subLimbs subLimbs_value ofLE_words)
open Crypto.BlsFpSub (addLimbs addLimbs_value)

def addResidues (a b : Words) : Words :=
  let sum := (addLimbs a b).1
  let reduced := subLimbs sum modulusWords
  if reduced.2 then sum else reduced.1

private theorem modulus_fits_two : 2 * modulus < B ^ 6 := by decide +kernel

theorem add_no_carry (a b : Words) (left : a.value < modulus) (right : b.value < modulus) :
    (addLimbs a b).2 = false := by
  have value := addLimbs_value a b
  have bound := modulus_fits_two
  cases c : (addLimbs a b).2
  · rfl
  · simp only [c, Bool.toNat_true, Nat.mul_one] at value
    omega

theorem sum_value (a b : Words) (left : a.value < modulus) (right : b.value < modulus) :
    (addLimbs a b).1.value = a.value + b.value := by
  simpa only [add_no_carry a b left right, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    using addLimbs_value a b

private theorem corrected_value (sum reduced : Nat) (borrow : Bool)
    (fit : sum < 2 * modulus) (small : reduced < B ^ 6)
    (subtraction : reduced + modulus = sum + B ^ 6 * borrow.toNat) :
    (if borrow then sum else reduced) = sum % modulus := by
  have modulusBound := modulus_fits_two
  cases borrow
  · simp only [Bool.false_eq_true, if_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at subtraction ⊢
    rw [Nat.mod_eq_sub_mod (by omega : modulus ≤ sum), Nat.mod_eq_of_lt (by omega : sum - modulus < modulus)]
    omega
  · simp only [if_true, Bool.toNat_true, Nat.mul_one] at subtraction ⊢
    rw [Nat.mod_eq_of_lt (by omega : sum < modulus)]

private theorem select_value (sum : Words) :
    (if (subLimbs sum modulusWords).2 then sum else (subLimbs sum modulusWords).1).value =
      if (subLimbs sum modulusWords).2 then sum.value else (subLimbs sum modulusWords).1.value := by
  split <;> rfl

attribute [local irreducible] addLimbs subLimbs

theorem residues_reference (a b : Words) (left : a.value < modulus) (right : b.value < modulus) :
    (addResidues a b).value = reference a.bytes b.bytes := by
  let sum := (addLimbs a b).1
  let reduced := subLimbs sum modulusWords
  have total : sum.value = a.value + b.value := sum_value a b left right
  have subtraction : reduced.1.value + modulus = sum.value + B ^ 6 * reduced.2.toNat := by
    rw [← modulusWords_value]
    exact subLimbs_value sum modulusWords
  rw [reference, ofLE_words, ofLE_words, addResidues, select_value, ← total]
  exact corrected_value sum.value reduced.1.value reduced.2 (by omega) reduced.1.value_lt subtraction

end Crypto.BlsFpAdd
