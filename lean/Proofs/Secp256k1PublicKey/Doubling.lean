import Proofs.Secp256k1PublicKey.Distinct
namespace Crypto.Secp256k1.PublicKey.Distinct

variable {F : Type} [Field F]

theorem doubling (x y : F) (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) (e : y^2 = x^3 + 7) :
    Z 7 x y x y ≠ 0 ∧
    X 7 x y x y / Z 7 x y x y = (3*x*x/(2*y))^2 - x - x ∧
    Y 7 x y x y / Z 7 x y x y = (3*x*x/(2*y))*(x-((3*x*x/(2*y))^2-x-x))-y := by
  have z : Z 7 x y x y = (2*y)^3 := by
    unfold Z
    linear_combination -6*y*e
  have ax : X 7 x y x y = 2*x*y*(y^2-63) := by unfold X; ring
  have ay : Y 7 x y x y = y^4+126*y^2-1323 := by
    unfold Y
    linear_combination -126*e
  rw [z, ax, ay]
  refine ⟨pow_ne_zero _ (mul_ne_zero h2 hy), ?_, ?_⟩
  · field_simp
    linear_combination 9*x*e
  · field_simp
    linear_combination (9*y^2-27*x^3+189)*e

end Crypto.Secp256k1.PublicKey.Distinct
