import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Ring.Nat

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

/-- The caller's cyclotomic power condition gives the multiplicative equation
that the coefficient proof expands. -/
theorem subgroup_equation {G : Type} [Monoid G] (a : G) (q : Nat) (positive : 0 < q)
    (member : a ^ (q ^ 2 - q + 1) = 1) :
    a ^ (q ^ 2) * a = a ^ q := by
  have fits : q ≤ q ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right q positive
  have exponents : q ^ 2 + 1 = (q ^ 2 - q + 1) + q := by omega
  rw [← pow_succ, exponents, pow_add, member, one_mul]

end Crypto.BlsFp12CyclotomicSquare
