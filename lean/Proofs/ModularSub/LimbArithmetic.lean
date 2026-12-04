import Reference.ModularSub
import Proofs.ModularAdd.LimbArithmetic
import Reference.ModularAdd

namespace Crypto.P256.ModAdd

open EthLib.Base.ByteOrder (ofLE toLE)

open Crypto.P256.ModSub (referenceDifference)

def subtractResidues (a b m : Words) : Words :=
  let diff := subLimbs a b
  if diff.2 then (addLimbs diff.1 m).1 else diff.1

theorem subtractResidues_value (a b m : Words) (left : a.value < m.value) (right : b.value < m.value) :
    (subtractResidues a b m).value = (a.value + m.value - b.value) % m.value := by
  let diff := subLimbs a b
  let sum := addLimbs diff.1 m
  have difference : diff.1.value + b.value = a.value + B ^ 4 * diff.2.toNat := subLimbs_value a b
  have differenceFits := diff.1.value_lt
  have addition : sum.1.value + B ^ 4 * sum.2.toNat = diff.1.value + m.value := addLimbs_value _ _
  have additionFits := sum.1.value_lt
  change (if diff.2 then sum.1 else diff.1).value = _
  cases borrowed : diff.2
  · simp only [borrowed, Bool.false_eq_true, if_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at difference ⊢
    rw [Nat.mod_eq_sub_mod (show m.value ≤ a.value + m.value - b.value by omega),
      Nat.mod_eq_of_lt (show a.value + m.value - b.value - m.value < m.value by omega)]
    omega
  · simp only [borrowed, if_true, Bool.toNat_true, Nat.mul_one] at difference ⊢
    have lt : a.value < b.value := by omega
    rw [Nat.mod_eq_of_lt (show a.value + m.value - b.value < m.value by omega)]
    cases carry : sum.2 <;> simp only [carry, Bool.toNat_false, Bool.toNat_true,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero] at addition <;> omega

theorem subtractResidues_bytes (a b m : Words) (left : a.value < m.value) (right : b.value < m.value) :
    toLE 32 (subtractResidues a b m).value = referenceDifference (toLE 32 a.value) (toLE 32 b.value) (toLE 32 m.value) := by
  have read (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  unfold referenceDifference
  rw [read, read, read, subtractResidues_value _ _ _ left right]

end Crypto.P256.ModAdd
