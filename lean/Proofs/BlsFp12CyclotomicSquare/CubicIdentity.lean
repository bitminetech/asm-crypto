import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

variable {R : Type} [CommRing R]

private theorem root_inverse (omega : R) (primitive : omega ^ 2 - omega + 1 = 0) :
    (1 - omega) * omega = 1 := by
  linear_combination -primitive

private theorem root_cancel {omega lhs rhs : R} (primitive : omega ^ 2 - omega + 1 = 0)
    (scaled : omega * lhs = omega * rhs) : lhs = rhs := by
  have inverse := root_inverse omega primitive
  have same := congrArg (fun value => (1 - omega) * value) scaled
  simpa only [← mul_assoc, inverse, one_mul] using same

/-- Coefficients of the cyclotomic membership equation, after reducing the powers of
the primitive sixth root. The two nonconstant equations each have an invertible scale. -/
theorem cyclotomic_coefficients (a b c y omega conjugateA conjugateB conjugateC : R)
    (primitive : omega ^ 2 - omega + 1 = 0)
    (constant : a * a + y * (omega ^ 2 + omega ^ 4) * b * c = conjugateA)
    (linear : (1 + omega ^ 2) * a * b + y * omega ^ 4 * c * c = omega * conjugateB)
    (quadratic : (1 + omega ^ 4) * a * c + omega ^ 2 * b * b = omega ^ 2 * conjugateC) :
    a * a - y * b * c = conjugateA ∧
      a * b - y * c * c = conjugateB ∧ b * b - a * c = conjugateC := by
  have fourth : omega ^ 4 = -omega := by
    linear_combination (omega ^ 2 + omega) * primitive
  rw [fourth] at constant linear quadratic
  refine ⟨?_, root_cancel primitive ?_, root_cancel primitive (root_cancel primitive ?_)⟩
  · linear_combination constant - y * b * c * primitive
  · linear_combination linear - a * b * primitive
  · linear_combination quadratic - a * c * primitive

/-- Granger–Scott's cubic squaring identities with basis relation x³ = y.
Each output is the corresponding coefficient of the ordinary square. -/
theorem cyclic_square (a b c y conjugateA conjugateB conjugateC : R)
    (constant : a * a - y * b * c = conjugateA)
    (linear : a * b - y * c * c = conjugateB)
    (quadratic : b * b - a * c = conjugateC) :
    a * a + 2 * y * b * c = 3 * (a * a) - 2 * conjugateA ∧
      2 * a * b + y * c * c = 3 * (y * c * c) + 2 * conjugateB ∧
      b * b + 2 * a * c = 3 * (b * b) - 2 * conjugateC := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -2 * constant
  · linear_combination 2 * linear
  · linear_combination -2 * quadratic

/-- The raw coefficients of the cubic product, before reassociating the field factors. -/
theorem cubic_square_of_membership (a b c y omega a' b' c' : R)
    (primitive : omega ^ 2 - omega + 1 = 0)
    (h0 : a * a + y * (omega ^ 2 * b * c + omega ^ 4 * c * b) = a')
    (h1 : a * b + omega ^ 2 * b * a + y * (omega ^ 4 * c) * c = omega * b')
    (h2 : a * c + omega ^ 2 * b * b + omega ^ 4 * c * a = omega ^ 2 * c') :
    3 * (a * a) - 2 * a' = a * a + y * (b * c + c * b) ∧
      3 * (y * c * c) + 2 * b' = a * b + b * a + y * c * c ∧
      3 * (b * b) - 2 * c' = a * c + b * b + c * a := by
  have e0 : a * a + y * (omega ^ 2 + omega ^ 4) * b * c = a' := by linear_combination h0
  have e1 : (1 + omega ^ 2) * a * b + y * omega ^ 4 * c * c = omega * b' := by linear_combination h1
  have e2 : (1 + omega ^ 4) * a * c + omega ^ 2 * b * b = omega ^ 2 * c' := by linear_combination h2
  obtain ⟨cx, cy, cz⟩ := cyclotomic_coefficients a b c y omega a' b' c' primitive e0 e1 e2
  obtain ⟨sq0, sq1, sq2⟩ := cyclic_square a b c y a' b' c' cx cy cz
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -sq0
  · linear_combination -sq1
  · linear_combination -sq2

end Crypto.BlsFp12CyclotomicSquare
