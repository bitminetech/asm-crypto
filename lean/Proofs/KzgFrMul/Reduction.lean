import Proofs.ModularAdd.LimbArithmetic

namespace Crypto.Kzg.FrMul

open Crypto.P256.ModAdd (Words B subLimbs subLimbs_value)

/-- One masked subtraction from the bounded Montgomery accumulator. -/
def reduceOnce (a m : Words) : Words :=
  let difference := subLimbs a m
  if difference.2 then a else difference.1

theorem reduceOnce_value (a m : Words) :
    (reduceOnce a m).value = if a.value < m.value then a.value else a.value - m.value := by
  let difference := subLimbs a m
  have rule : difference.1.value + m.value = a.value + B ^ 4 * difference.2.toNat := subLimbs_value a m
  have bound := difference.1.value_lt
  change (if difference.2 then a else difference.1).value = _
  cases borrowed : difference.2 with
  | false =>
    simp only [borrowed, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at rule
    have fits : ¬a.value < m.value := by omega
    simp only [Bool.false_eq_true, if_false, fits]
    omega
  | true =>
    have borrows : a.value < m.value := by
      rw [borrowed, Bool.toNat_true, Nat.mul_one] at rule
      omega
    simp only [if_true, borrows]

end Crypto.Kzg.FrMul
