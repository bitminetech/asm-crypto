import Proofs.BlsFp12CyclotomicSquare.TowerOperations

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Crypto.BlsFp12CyclotomicSquare

open EthLib.Cryptography.Bls (Fp2 Fp6 Fp12)

def fastSquareCubic {R : Type} [CommRing R] (root : R) (conjugate : R → R)
    (u : R × R × R) : R × R × R :=
  (3 * (u.1 * u.1) - 2 * conjugate u.1,
   3 * (root * u.2.2 * u.2.2) + 2 * conjugate u.2.1,
   3 * (u.2.1 * u.2.1) - 2 * conjugate u.2.2)

abbrev cubicFastSquare : Cubic → Cubic := fastSquareCubic quarticRoot quarticConj

theorem expand_coefficient_square (a : Fp12) :
    expand (coefficientSquare a) = cubicFastSquare (expand a) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply QuadraticAlgebra.ext <;>
    simp only [coefficient_formula, expand, cubicFastSquare, fastSquareCubic, Fp12.cyclotomicSquare,
      quarticRoot, quarticConj, Fp2.mulByOnePlusI_eq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, one_mul, mul_one, zero_mul, mul_zero,
      zero_add, add_zero] <;> ring

set_option maxHeartbeats 2000000 in
/-- Prove ordinary squaring from the three coefficients of the membership equation. -/
theorem square_of_expanded_membership (a : Fp12) (omega : Quartic)
    (primitive : omega ^ 2 - omega + 1 = 0)
    (membership : cubicMul ((expand a).1, omega ^ 2 * (expand a).2.1, omega ^ 4 * (expand a).2.2) (expand a) =
      (quarticConj (expand a).1, omega * quarticConj (expand a).2.1, omega ^ 2 * quarticConj (expand a).2.2)) :
    coefficientSquare a = reference a := by
  have h0 := congrArg Prod.fst membership
  have h1 := congrArg (fun t : Cubic => t.2.1) membership
  have h2 := congrArg (fun t : Cubic => t.2.2) membership
  simp only [cubicMul, productCubic] at h0 h1 h2
  obtain ⟨out0, out1, out2⟩ := cubic_square_of_membership (expand a).1 (expand a).2.1 (expand a).2.2 quarticRoot omega
    (quarticConj (expand a).1) (quarticConj (expand a).2.1) (quarticConj (expand a).2.2)
    primitive h0 h1 h2
  apply expand_injective
  rw [expand_coefficient_square, reference, expand_mul]
  exact Prod.ext out0 (Prod.ext out1 out2)

end Crypto.BlsFp12CyclotomicSquare
