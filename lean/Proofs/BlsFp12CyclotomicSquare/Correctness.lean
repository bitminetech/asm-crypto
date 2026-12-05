import Proofs.BlsFp12CyclotomicSquare.Frobenius
import Proofs.BlsFp12CyclotomicSquare.Tower
import Proofs.BlsFp12CyclotomicSquare.Subgroup

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

open EthLib.Cryptography.Bls (Fp Fp2 Fp12)

private theorem omega_cube (omega : Fp2) (root : omega ^ 2 - omega + 1 = 0) :
    omega ^ 3 = -1 := by
  linear_combination (omega + 1) * root

private theorem omega_fourth (omega : Fp2) (root : omega ^ 2 - omega + 1 = 0) :
    omega ^ 4 = -omega := by
  linear_combination (omega ^ 2 + omega) * root

private theorem omega_fifth (omega : Fp2) (root : omega ^ 2 - omega + 1 = 0) :
    omega ^ 5 = -(omega ^ 2) := by
  linear_combination (omega ^ 3 + omega ^ 2) * root

private theorem omega_sixth (omega : Fp2) (root : omega ^ 2 - omega + 1 = 0) :
    omega ^ 6 = 1 := by
  rw [show (6 : Nat) = 3 * 2 from rfl, pow_mul, omega_cube omega root]
  ring

private theorem quartic_const_mul (a b : Fp2) :
    quarticConst (a * b) = quarticConst a * quarticConst b := by
  apply QuadraticAlgebra.ext <;> simp [quarticConst]

private theorem quartic_const_pow (a : Fp2) (n : Nat) :
    quarticConst (a ^ n) = quarticConst a ^ n := by
  induction n with
  | zero => rfl
  | succ n induction => rw [pow_succ, quartic_const_mul, induction, pow_succ]

theorem expand_twist (a : Fp12) (omega : Fp2) (root : omega ^ 2 - omega + 1 = 0) :
    let (x, y, z) := expand a
    expand (twist omega a) =
      (quarticConj x, quarticConst omega * quarticConj y, quarticConst omega ^ 2 * quarticConj z) := by
  simp only [← quartic_const_pow]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply QuadraticAlgebra.ext <;>
    simp [expand, twist_eq, quarticConst, quarticConj, omega_cube omega root,
      omega_fourth omega root, omega_fifth omega root]

theorem expand_twist_squared (a : Fp12) (omega : Fp2) (root : omega ^ 2 - omega + 1 = 0) :
    let (x, y, z) := expand a
    expand (twist (omega ^ 2) a) =
      (x, quarticConst omega ^ 2 * y, quarticConst omega ^ 4 * z) := by
  have powFour : (omega ^ 2) ^ (4 : Nat) = omega ^ 2 := by
    rw [← pow_mul, show (2 : Nat) * 4 = 6 + 2 from rfl, pow_add, omega_sixth omega root, one_mul]
  have powFive : (omega ^ 2) ^ (5 : Nat) = omega ^ 4 := by
    rw [← pow_mul, show (2 : Nat) * 5 = 6 + 4 from rfl, pow_add, omega_sixth omega root, one_mul]
  have powThree : (omega ^ 2) ^ (3 : Nat) = 1 := by
    rw [← pow_mul, show (2 : Nat) * 3 = 6 from rfl, omega_sixth omega root]
  simp only [← quartic_const_pow]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply QuadraticAlgebra.ext <;>
    simp [expand, twist_eq, quarticConst, powFour, powFive, powThree, ← pow_mul]

theorem coefficient_square_correct (a : Fp12) (member : InSubgroup a) :
    coefficientSquare a = reference a := by
  have exponent : q ^ 2 = Fp.modulus ^ 4 := by simp only [q, ← pow_mul, Nat.reduceMul]
  have subgroup : a ^ (q ^ 2 - q + 1) = 1 := by rw [exponent]; exact member
  have equation := subgroup_equation a q (by decide +kernel) subgroup
  rw [pow_q_squared_eq_twist, pow_q_eq_twist] at equation
  have displayed := congrArg expand equation
  rw [expand_mul, expand_twist_squared a sixthRoot sixth_root_primitive,
    expand_twist a sixthRoot sixth_root_primitive] at displayed
  have primitive : (quarticConst sixthRoot) ^ 2 - quarticConst sixthRoot + 1 = 0 := by
    rw [← quartic_const_pow]
    apply QuadraticAlgebra.ext
    · simpa [quarticConst] using sixth_root_primitive
    · simp [quarticConst]
      rfl
  exact square_of_expanded_membership a (quarticConst sixthRoot) primitive displayed

/-- In the cyclotomic subgroup, EthLib's specialized square equals its ordinary product. -/
theorem ethlib_cyclotomic_square_correct (a : Fp12) (member : InSubgroup a) :
    a.cyclotomicSquare = a * a := by
  rw [← coefficient_formula]
  exact coefficient_square_correct a member

#print axioms coefficient_square_correct
#print axioms ethlib_cyclotomic_square_correct

end Crypto.BlsFp12CyclotomicSquare
