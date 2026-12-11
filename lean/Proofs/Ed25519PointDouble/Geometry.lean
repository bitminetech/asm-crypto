import Proofs.Ed25519PointDouble.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Crypto.Ed25519.PointDouble

open Crypto.Ed25519.PointEncode (prime)
open EthLib.Cryptography.PowMod (natCast_pow_eq_one_iff)

abbrev F := ZMod prime

def coefficientNat : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

def coefficient : F := (coefficientNat : F)

def OnCurve (x y : F) : Prop :=
  y ^ 2 - x ^ 2 = 1 + coefficient * x ^ 2 * y ^ 2

def affineDouble (x y : F) : F × F :=
  (2 * x * y / (1 + coefficient * x ^ 2 * y ^ 2),
    (y ^ 2 + x ^ 2) / (1 - coefficient * x ^ 2 * y ^ 2))

private theorem squarePower {x : F} (nonzero : x ≠ 0) :
    (x ^ 2) ^ ((prime - 1) / 2) = 1 := by
  rw [← pow_mul, show 2 * ((prime - 1) / 2) = prime - 1 by decide +kernel]
  exact ZMod.pow_card_sub_one_eq_one nonzero

private theorem nonsquare {n : Nat}
    (pow : Nat.powMod n ((prime - 1) / 2) prime ≠ 1 % prime)
    (ne : (n : F) ≠ 0) {x : F} : x ^ 2 ≠ (n : F) := by
  intro eq
  have nz : x ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide)] at eq
    exact ne eq.symm
  exact pow ((natCast_pow_eq_one_iff prime n _).mp (eq ▸ squarePower nz))

private theorem coefficient_nonsquare (x : F) : x ^ 2 ≠ coefficient :=
  nonsquare (n := coefficientNat) (by decide +kernel)
    ((ZMod.natCast_eq_zero_iff _ _).not.mpr (by decide +kernel))

private theorem neg_coefficient_nonsquare (x : F) : x ^ 2 ≠ -coefficient := by
  rw [show -coefficient = ((prime - coefficientNat : Nat) : F) by
    rw [Nat.cast_sub (by decide +kernel), ZMod.natCast_self, zero_sub]
    rfl]
  exact nonsquare (n := prime - coefficientNat) (by decide +kernel)
    ((ZMod.natCast_eq_zero_iff _ _).not.mpr (by decide +kernel))

private theorem denominators {x y : F} (curve : OnCurve x y) :
    x ^ 2 - y ^ 2 ≠ 0 ∧ 2 + (x ^ 2 - y ^ 2) ≠ 0 := by
  change y ^ 2 - x ^ 2 = 1 + coefficient * x ^ 2 * y ^ 2 at curve
  constructor
  · intro zero
    have eq : -coefficient * (x * y) ^ 2 = 1 := by linear_combination curve + zero
    have nz : x * y ≠ 0 := by
      intro z
      simp [z] at eq
    apply neg_coefficient_nonsquare ((x * y)⁻¹)
    rw [inv_pow, ← one_div]; exact ((eq_div_iff (pow_ne_zero 2 nz)).mpr eq).symm
  · intro zero
    have eq : coefficient * (x * y) ^ 2 = 1 := by linear_combination -curve - zero
    have nz : x * y ≠ 0 := by
      intro z
      simp [z] at eq
    apply coefficient_nonsquare ((x * y)⁻¹)
    rw [inv_pow, ← one_div]; exact ((eq_div_iff (pow_ne_zero 2 nz)).mpr eq).symm

/-- Reduction of the dedicated RFC formula to the affine Edwards addition law. -/
theorem affine_formula {x y : F} (curve : OnCurve x y) :
    let g := x ^ 2 - y ^ 2
    let f := 2 + g
    g ≠ 0 ∧ f ≠ 0 ∧
      ((-2 * x * y) / g, (x ^ 2 + y ^ 2) / f) = affineDouble x y := by
  dsimp only
  obtain ⟨g, f⟩ := denominators curve
  refine ⟨g, f, ?_⟩
  change y ^ 2 - x ^ 2 = 1 + coefficient * x ^ 2 * y ^ 2 at curve
  have plus : 1 + coefficient * x ^ 2 * y ^ 2 = -(x ^ 2 - y ^ 2) := by
    linear_combination -curve
  have minus : 1 - coefficient * x ^ 2 * y ^ 2 = 2 + (x ^ 2 - y ^ 2) := by
    linear_combination curve
  unfold affineDouble
  rw [plus, minus, div_neg]
  congr 1
  all_goals ring

theorem affineDouble_onCurve {x y : F} (curve : OnCurve x y) :
    OnCurve (affineDouble x y).1 (affineDouble x y).2 := by
  obtain ⟨g, f, eq⟩ := affine_formula curve
  rw [← eq]
  dsimp only
  unfold OnCurve at *
  field_simp [g, f]
  linear_combination (4 * (x ^ 2 + y ^ 2) ^ 2) * curve

end Crypto.Ed25519.PointDouble

namespace Crypto.Ed25519.PointDouble

structure Extended where
  x : F
  y : F
  z : F
  t : F

def Extended.affine (p : Extended) : F × F := (p.x / p.z, p.y / p.z)

def Extended.WellFormed (p : Extended) : Prop :=
  p.z ≠ 0 ∧ OnCurve p.affine.1 p.affine.2 ∧ p.x * p.y = p.z * p.t

/-- RFC 8032 §5.1.4, preserving its exact choice of extended representatives. -/
def Extended.double (p : Extended) : Extended :=
  let a := p.x ^ 2
  let b := p.y ^ 2
  let h := a + b
  let e := h - (p.x + p.y) ^ 2
  let g := a - b
  let f := 2 * p.z ^ 2 + g
  ⟨e * f, g * h, f * g, e * h⟩

theorem Extended.double_result (p : Extended) (good : p.WellFormed) :
    p.double.WellFormed ∧ p.double.affine = affineDouble p.affine.1 p.affine.2 := by
  obtain ⟨nz, curve, _⟩ := good
  let x := p.affine.1
  let y := p.affine.2
  have px : p.x = x * p.z := (div_mul_cancel₀ p.x nz).symm
  have py : p.y = y * p.z := (div_mul_cancel₀ p.y nz).symm
  obtain ⟨g, f, affine⟩ := affine_formula curve
  let scale := p.z ^ 2
  have scale_ne : scale ≠ 0 := pow_ne_zero 2 nz
  let eg := -2 * x * y
  let gg := x ^ 2 - y ^ 2
  let fg := 2 + gg
  let hg := x ^ 2 + y ^ 2
  have shape : p.double = ⟨eg * fg * scale ^ 2, gg * hg * scale ^ 2,
      fg * gg * scale ^ 2, eg * hg * scale ^ 2⟩ := by
    have k (u v w : F) :
        (⟨u, v, w, p.t⟩ : Extended).double =
        (⟨(u ^ 2 + v ^ 2 - (u + v) ^ 2) * (2 * w ^ 2 + (u ^ 2 - v ^ 2)),
          (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2), (2 * w ^ 2 + (u ^ 2 - v ^ 2)) * (u ^ 2 - v ^ 2),
          (u ^ 2 + v ^ 2 - (u + v) ^ 2) * (u ^ 2 + v ^ 2)⟩ : Extended) := rfl
    have rebuild : p = ⟨p.x, p.y, p.z, p.t⟩ := by cases p; rfl
    conv_lhs => rw [rebuild, px, py, k]
    congr 1 <;> dsimp [eg, fg, gg, hg, scale] <;> ring
  have normalized : p.double.affine = affineDouble x y := by
    rw [← affine, Extended.affine, shape]
    congr 1
    · show (eg * fg * scale ^ 2) / (fg * gg * scale ^ 2) = eg / gg
      field_simp [show gg ≠ 0 from g, show fg ≠ 0 from f, scale_ne]
    · show (gg * hg * scale ^ 2) / (fg * gg * scale ^ 2) = hg / fg
      field_simp [show gg ≠ 0 from g, show fg ≠ 0 from f, scale_ne]
  exact ⟨⟨by rw [shape]; exact mul_ne_zero (mul_ne_zero f g) (pow_ne_zero 2 scale_ne),
    by rw [normalized]; exact affineDouble_onCurve curve,
    by rw [shape]; dsimp only; ring⟩, normalized⟩

end Crypto.Ed25519.PointDouble
