import Proofs.Secp256k1PublicKey.FieldView
import Proofs.Secp256k1PublicKey.Distinct

namespace Crypto.Secp256k1.PublicKey

open EthLib.Cryptography.Secp256k1 (Fp Point)
open Crypto.Secp256k1.PointAdd (Montgomery)
open Distinct (X Y Z)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Coordinates before the common projective scale is cancelled. -/
structure Formula (r : PointMul.Point) (x y u w k : K) : Prop where
  scale_ne : k ≠ 0
  xEq : v r.x = k * X 7 x y u w
  yEq : v r.y = k * Y 7 x y u w
  zEq : v r.z = k * Z 7 x y u w

theorem addition_formula {p q : PointMul.Point} {x y u w : Fp}
    (hp : Rep p (.affine x y)) (hq : Rep q (.affine u w)) :
    Formula (PointAdd.reference p q) (Fp.toZMod x) (Fp.toZMod y)
      (Fp.toZMod u) (Fp.toZMod w) ((v p.z * v q.z)^2) := by
  obtain ⟨pz, px, py⟩ := hp
  obtain ⟨qz, qx, qy⟩ := hq
  refine ⟨pow_ne_zero 2 (mul_ne_zero pz qz), ?_, ?_, ?_⟩
  all_goals
    simp only [PointAdd.reference, v_add, v_sub, v_mul, v_coefficient, px, py, qx, qy, X, Y, Z]
    ring

theorem doubling_formula {p : PointMul.Point} {x y : Fp}
    (hp : Rep p (.affine x y)) (onCurve : (Point.affine x y).isOnCurve = true) :
    Formula (PointMul.double p) (Fp.toZMod x) (Fp.toZMod y)
      (Fp.toZMod x) (Fp.toZMod y) ((v p.z)^4) := by
  obtain ⟨pz, px, py⟩ := hp
  have e := equation onCurve
  refine ⟨pow_ne_zero 4 pz, ?_, ?_, ?_⟩
  all_goals
    simp only [PointMul.double, PointDouble.reference,
      show PointDouble.Montgomery.add = PointAdd.Montgomery.add from rfl,
      show PointDouble.Montgomery.sub = PointAdd.Montgomery.sub from rfl,
      show PointDouble.Montgomery.mul = PointAdd.Montgomery.mul from rfl,
      show PointDouble.coefficient = PointAdd.coefficient from rfl,
      v_add, v_sub, v_mul, v_coefficient, px, py, X, Y, Z]
  · ring
  · linear_combination 126 * (v p.z)^4 * e
  · linear_combination 6 * Fp.toZMod y * (v p.z)^4 * e

theorem double_infinity {p : PointMul.Point} (hp : Rep p .infinity) :
    Rep (PointMul.double p) .infinity := by
  obtain ⟨px, pz, py⟩ := hp
  simp only [Rep, PointMul.double, PointDouble.reference,
    show PointDouble.Montgomery.add = PointAdd.Montgomery.add from rfl,
    show PointDouble.Montgomery.sub = PointAdd.Montgomery.sub from rfl,
    show PointDouble.Montgomery.mul = PointAdd.Montgomery.mul from rfl,
    v_add, v_sub, v_mul, px, pz, zero_mul, mul_zero, add_zero, sub_zero, zero_add]
  exact ⟨trivial, trivial, mul_ne_zero (mul_ne_zero py py) (mul_ne_zero py py)⟩

theorem infinity_add {p q : PointMul.Point} {x y : Fp} (hp : Rep p .infinity)
    (hq : Rep q (.affine x y)) (onCurve : (Point.affine x y).isOnCurve = true) :
    Rep (PointAdd.reference p q) (.affine x y) := by
  obtain ⟨px, pz, py⟩ := hp
  obtain ⟨qz, qx, qy⟩ := hq
  have hy := y_ne onCurve
  simp only [Rep, PointAdd.reference, v_add, v_sub, v_mul, px, pz, qx, qy, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · convert mul_ne_zero (mul_ne_zero py (mul_ne_zero hy qz)) (mul_ne_zero py qz) using 1
    ring
  · ring
  · ring

end Crypto.Secp256k1.PublicKey
