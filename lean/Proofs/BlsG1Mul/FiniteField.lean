import Proofs.BlsG1Mul.GroupBridge

set_option autoImplicit false

namespace Crypto.BlsG1Mul

theorem finite_derivatives {K : Type} [Field K] (x y z : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h4 : (4 : K) ≠ 0)
    (hz : z ≠ 0) (he : y ^ 2 = x ^ 3 + 4 * z ^ 6) :
    3 * x ^ 2 ≠ 0 ∨ 2 * y ≠ 0 := by
  by_cases hy : y = 0
  · left
    have hx : x ≠ 0 := by
      intro hx
      subst x
      subst y
      simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_add] at he
      exact (mul_ne_zero h4 (pow_ne_zero _ hz)) he.symm
    exact mul_ne_zero h3 (pow_ne_zero _ hx)
  · exact Or.inr (mul_ne_zero h2 hy)

#print axioms finite_derivatives
end Crypto.BlsG1Mul
