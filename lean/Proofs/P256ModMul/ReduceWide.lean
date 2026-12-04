import Proofs.KzgFrMul.Reduction
import Proofs.P256ModMul.Montgomery

namespace Crypto.P256.ModMul

open Crypto.P256.ModAdd (Words subLimbs subLimbs_value)
open Crypto.Poly1305 (Word)

def wideValue (lo : Words) (high : Word) : Nat := lo.value + radix * high.toNat

def reduceWide (lo modulus : Words) (high : Word) : Words :=
  let difference := subLimbs lo modulus
  if high == 0 && difference.2 then lo else difference.1

theorem reduceWide_value (lo modulus : Words) (high : Word) (bound : wideValue lo high < 2 * modulus.value) :
    (reduceWide lo modulus high).value =
      if wideValue lo high < modulus.value then wideValue lo high else wideValue lo high - modulus.value := by
  let difference := subLimbs lo modulus
  have rule : difference.1.value + modulus.value = lo.value + radix * difference.2.toNat :=
    subLimbs_value lo modulus
  have m_lt : modulus.value < radix := modulus.value_lt
  have lo_lt : lo.value < radix := lo.value_lt
  have diff_lt : difference.1.value < radix := difference.1.value_lt
  have high_small : high.toNat ≤ 1 := by
    unfold wideValue at bound
    norm_num [radix, wordRadix] at bound m_lt
    omega
  change (if high == 0 && difference.2 then lo else difference.1).value = _
  by_cases zero : high = 0
  · subst high
    have empty : wideValue lo (0 : Word) = lo.value := by
      unfold wideValue
      rw [show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    rw [empty]
    simp only [beq_self_eq_true, Bool.true_and]
    cases borrow : difference.2
    · simp only [borrow, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at rule
      rw [if_neg (by omega : ¬lo.value < modulus.value)]
      simp only [Bool.false_eq_true, if_false]
      omega
    · simp only [borrow, Bool.toNat_true, Nat.mul_one] at rule
      rw [if_pos (by omega : lo.value < modulus.value)]
      rfl
  · have notNatZero : high.toNat ≠ 0 := by
      intro eq
      exact zero (BitVec.eq_of_toNat_eq eq)
    have one : high.toNat = 1 := by omega
    have bv : (high == 0) = false := beq_eq_false_iff_ne.mpr zero
    simp only [bv, Bool.false_and, Bool.false_eq_true, if_false, wideValue, one, Nat.mul_one] at bound ⊢
    rw [if_neg (by omega : ¬lo.value + radix < modulus.value)]
    cases borrow : difference.2
    · simp only [borrow, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at rule
      omega
    · simp only [borrow, Bool.toNat_true, Nat.mul_one] at rule
      omega

end Crypto.P256.ModMul
