import Proofs.Secp256k1PublicKey.Projective
import Proofs.Secp256k1PublicKey.Doubling

namespace Crypto.Secp256k1.PublicKey
open EthLib.Cryptography.Secp256k1 (Fp Point)
open EthLib.Cryptography.ShortWeierstrass (Params)
open Distinct (X Y Z)
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

private theorem two : (2 : K) ≠ 0 := by decide +kernel

private theorem formula_affine {r : PointMul.Point} {x y u w k : K} {a b : Fp}
    (f : Formula r x y u w k) (nz : Z 7 x y u w ≠ 0)
    (hx : X 7 x y u w / Z 7 x y u w = Fp.toZMod a)
    (hy : Y 7 x y u w / Z 7 x y u w = Fp.toZMod b) : Rep r (.affine a b) := by
  rw [Rep, f.xEq, f.yEq, f.zEq, (div_eq_iff nz).mp hx, (div_eq_iff nz).mp hy]
  exact ⟨mul_ne_zero f.scale_ne nz, mul_left_comm _ _ _, mul_left_comm _ _ _⟩

private theorem self_formula {r : PointMul.Point} {x y : Fp} {k : K}
    (f : Formula r (Fp.toZMod x) (Fp.toZMod y) (Fp.toZMod x) (Fp.toZMod y) k)
    (onCurve : (Point.affine x y).isOnCurve = true) :
    Rep r (.affine x y + .affine x y) := by
  have hy := y_ne onCurve
  have hne : y ≠ -y := by
    intro h
    have e := congrArg Fp.toZMod h
    rw [map_neg] at e
    exact mul_ne_zero two hy (by linear_combination e)
  obtain ⟨nz, hx, hv⟩ := Distinct.doubling _ _ two hy (equation onCurve)
  change Rep _ (EthLib.Cryptography.ShortWeierstrass.Point.add _ _)
  simp only [EthLib.Cryptography.ShortWeierstrass.Point.add, ↓reduceIte, if_neg hne,
    show (Params.a : Fp) = 0 from rfl, show (Params.inv : Fp → Fp) = Fp.inv from rfl]
  apply formula_affine f nz
  all_goals simp only [map_sub, map_mul, Fp.toZMod_inv, ← div_eq_mul_inv,
    show Fp.toZMod 3 = 3 from by decide +kernel, show Fp.toZMod 2 = 2 from by decide +kernel]
  · simpa only [pow_two] using hx
  · simpa only [pow_two] using hv

theorem double_rep {p : PointMul.Point} {a : Point} (rep : Rep p a)
    (ha : a.isOnCurve = true) : Rep (PointMul.double p) (a + a) := by
  cases a with
  | infinity => exact double_infinity rep
  | affine x y => exact self_formula (doubling_formula rep ha) ha

theorem add_rep {p q : PointMul.Point} {a : Point} {u w : Fp} (rep : Rep p a)
    (hq : Rep q (.affine u w)) (ha : a.isOnCurve = true)
    (hb : (Point.affine u w).isOnCurve = true) (finite : a + .affine u w ≠ Point.infinity) :
    Rep (PointAdd.reference p q) (a + .affine u w) := by
  cases a with
  | infinity => exact infinity_add rep hq hb
  | affine x y =>
    have f := addition_formula rep hq
    by_cases same : x = u
    · subst u
      have eq : Fp.toZMod w ^ 2 = Fp.toZMod y ^ 2 := (equation hb).trans (equation ha).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
      · have e := Fp.toZMod.injective h
        subst w
        exact self_formula f ha
      · exfalso
        apply finite
        have hneg : w = -y := Fp.toZMod.injective (by rw [map_neg]; exact h)
        change EthLib.Cryptography.ShortWeierstrass.Point.add _ _ = _
        simp only [EthLib.Cryptography.ShortWeierstrass.Point.add, ↓reduceIte, if_pos hneg]
    · have diff : Fp.toZMod x ≠ Fp.toZMod u := fun h => same (Fp.toZMod.injective h)
      have nz := Distinct.z_ne_zero _ _ _ _ _ two cubic_ne diff (equation ha) (equation hb)
      have nzx := sub_ne_zero.mpr diff.symm
      change Rep _ (EthLib.Cryptography.ShortWeierstrass.Point.add _ _)
      simp only [EthLib.Cryptography.ShortWeierstrass.Point.add, if_neg same,
        show (Params.inv : Fp → Fp) = Fp.inv from rfl]
      apply formula_affine f nz
      all_goals simp only [map_sub, map_mul, Fp.toZMod_inv, ← div_eq_mul_inv]
      · simpa only [pow_two] using Distinct.x_formula _ _ _ _ _ nzx nz (equation ha) (equation hb)
      · simpa only [pow_two] using Distinct.y_formula _ _ _ _ _ nzx nz (equation ha) (equation hb)

end Crypto.Secp256k1.PublicKey
