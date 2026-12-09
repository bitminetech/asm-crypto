import Proofs.P256PointAdd.Distinct
namespace Crypto.P256.PointAdd.Distinct
variable {K : Type} [Field K]
set_option maxHeartbeats 4000000

theorem inverse_output (b x y : K) (h2 : (2 : K) ≠ 0)
    (noRoot : ∀ r : K, r^3-3*r+b ≠ 0)
    (h : y^2 = x^3-3*x+b) :
    X b x y x (-y) = 0 ∧ Z b x y x (-y) = 0 ∧ Y b x y x (-y) ≠ 0 := by
  constructor
  · unfold X; ring
  constructor
  · unfold Z; ring
  · have hy : Y b x y x (-y) = C b x x := by
      dsimp [Y, C]
      linear_combination (b+x^3-3*x+y^2)*h
    rw [hy]
    exact c_ne_zero b x x h2 noRoot
end Crypto.P256.PointAdd.Distinct

namespace Crypto.P256.PointDouble.Homogeneous
variable {K : Type} [Field K]

/-- Doubling a genuine homogeneous infinity keeps a nonzero representative. -/
theorem infinity_output (b y : K) (hy : y ≠ 0) :
    X b 0 y 0 = 0 ∧ Z y 0 = 0 ∧ Y b 0 y 0 ≠ 0 := by
  constructor
  · simp [X]
  constructor
  · simp [Z]
  · simpa [Y, pow_succ] using (pow_ne_zero 4 hy)
end Crypto.P256.PointDouble.Homogeneous

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Fp Montgomery)

/-- A finite P-256 point doubles to a finite point: the curve has no finite
    point with zero Y coordinate. -/
theorem finite_double_z_ne_zero (p : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hz : Montgomery.toFin p.z ≠ 0) :
    Montgomery.toFin (PointDouble.reference (PointAdd.doublePoint p)).z ≠ 0 := by
  have hy := PointAdd.finite_y_ne_zero p hp hz
  have hyv : PointDouble.view p.y ≠ 0 :=
    fun h => hy ((PointDouble.view_eq_zero_iff _).mp h)
  have hzv : PointDouble.view p.z ≠ 0 :=
    fun h => hz ((PointDouble.view_eq_zero_iff _).mp h)
  have h8 : (8 : ZMod Fp.modulus) ≠ 0 := by decide +kernel
  intro h
  have h' := (PointDouble.view_eq_zero_iff _).mpr h
  rw [PointDouble.view_ref_z] at h'
  exact (mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 3 hyv)) hzv) h'
end Crypto.P256.PointMul

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Fp Montgomery)

/-- Doubling a genuine infinity produces a genuine infinity. -/
theorem infinity_double_coordinates (p : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hz : Montgomery.toFin p.z = 0) :
    let q := PointDouble.reference (PointAdd.doublePoint p)
    Montgomery.toFin q.x = 0 ∧ Montgomery.toFin q.z = 0 ∧ Montgomery.toFin q.y ≠ 0 := by
  have hx := (PointDouble.view_eq_zero_iff p.x).mpr (hp.2 hz).1
  have hzv := (PointDouble.view_eq_zero_iff p.z).mpr hz
  have hy : PointDouble.view p.y ≠ 0 :=
    fun h => (hp.2 hz).2 ((PointDouble.view_eq_zero_iff p.y).mp h)
  have h := PointDouble.Homogeneous.infinity_output
    (Fp.toZMod EthLib.Cryptography.Secp256r1.b) (PointDouble.view p.y) hy
  have hq : PointDouble.view (PointDouble.reference (PointAdd.doublePoint p)).x = 0 ∧
      PointDouble.view (PointDouble.reference (PointAdd.doublePoint p)).z = 0 ∧
      PointDouble.view (PointDouble.reference (PointAdd.doublePoint p)).y ≠ 0 := by
    simpa only [PointDouble.view_ref_x, PointDouble.view_ref_y, PointDouble.view_ref_z,
      PointAdd.doublePoint, hx, hzv] using h
  exact ⟨(PointDouble.view_eq_zero_iff _).mp hq.1,
    (PointDouble.view_eq_zero_iff _).mp hq.2.1,
    fun h => hq.2.2 ((PointDouble.view_eq_zero_iff _).mpr h)⟩
end Crypto.P256.PointMul

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Montgomery)
private abbrev v := PointDouble.view

/-- Adding two genuine infinities keeps a genuine infinity. -/
theorem infinities_add_coordinates (p q : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hq : PointAdd.validPoint q)
    (hpz : Montgomery.toFin p.z = 0) (hqz : Montgomery.toFin q.z = 0) :
    Montgomery.toFin (PointAdd.reference p q).x = 0 ∧
    Montgomery.toFin (PointAdd.reference p q).z = 0 ∧
    Montgomery.toFin (PointAdd.reference p q).y ≠ 0 := by
  have px := (PointDouble.view_eq_zero_iff p.x).mpr (hp.2 hpz).1
  have qx := (PointDouble.view_eq_zero_iff q.x).mpr (hq.2 hqz).1
  have pz := (PointDouble.view_eq_zero_iff p.z).mpr hpz
  have qz := (PointDouble.view_eq_zero_iff q.z).mpr hqz
  have py : v p.y ≠ 0 := fun h => (hp.2 hpz).2 ((PointDouble.view_eq_zero_iff _).mp h)
  have qy : v q.y ≠ 0 := fun h => (hq.2 hqz).2 ((PointDouble.view_eq_zero_iff _).mp h)
  have vx : v (PointAdd.reference p q).x = 0 := by
    simp only [v, PointAdd.reference, PointDouble.view_add, PointDouble.view_sub,
      PointDouble.view_mul, px, qx, pz, qz]
    ring
  have vz : v (PointAdd.reference p q).z = 0 := by
    simp only [v, PointAdd.reference, PointDouble.view_add, PointDouble.view_sub,
      PointDouble.view_mul, px, qx, pz, qz]
    ring
  have vy : v (PointAdd.reference p q).y = (v p.y)^2 * (v q.y)^2 := by
    simp only [v, PointAdd.reference, PointDouble.view_add, PointDouble.view_sub,
      PointDouble.view_mul, px, qx, pz, qz]
    ring
  exact ⟨(PointDouble.view_eq_zero_iff _).mp vx, (PointDouble.view_eq_zero_iff _).mp vz,
    fun h => (mul_ne_zero (pow_ne_zero 2 py) (pow_ne_zero 2 qy))
      (vy.symm.trans ((PointDouble.view_eq_zero_iff _).mpr h))⟩
end Crypto.P256.PointMul

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Montgomery)
private abbrev w := PointDouble.view

/-- A genuine infinity added to a finite curve point has nonzero Z. -/
theorem infinity_add_finite_z_ne_zero (p q : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hq : PointAdd.validPoint q)
    (hpz : Montgomery.toFin p.z = 0) (hqz : Montgomery.toFin q.z ≠ 0) :
    Montgomery.toFin (PointAdd.reference p q).z ≠ 0 := by
  have px := (PointDouble.view_eq_zero_iff p.x).mpr (hp.2 hpz).1
  have pz := (PointDouble.view_eq_zero_iff p.z).mpr hpz
  have py : w p.y ≠ 0 := fun h => (hp.2 hpz).2 ((PointDouble.view_eq_zero_iff _).mp h)
  have qy : w q.y ≠ 0 := fun h => PointAdd.finite_y_ne_zero q hq hqz ((PointDouble.view_eq_zero_iff _).mp h)
  have qz : w q.z ≠ 0 := fun h => hqz ((PointDouble.view_eq_zero_iff _).mp h)
  have vz : w (PointAdd.reference p q).z = (w p.y)^2 * w q.y * w q.z := by
    simp only [w, PointAdd.reference, PointDouble.view_add, PointDouble.view_sub,
      PointDouble.view_mul, px, pz]
    ring
  intro h
  have h' := (PointDouble.view_eq_zero_iff _).mpr h
  change w (PointAdd.reference p q).z = 0 at h'
  rw [vz] at h'
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 py) qy) qz) h'
end Crypto.P256.PointMul

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Fp Montgomery)
private abbrev b : ZMod Fp.modulus := Fp.toZMod EthLib.Cryptography.Secp256r1.b
set_option maxHeartbeats 4000000

/-- Finite inverse inputs produce a genuine projective infinity. -/
theorem finite_inverse_coordinates (p q : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hpz : Montgomery.toFin p.z ≠ 0)
    (hqz : Montgomery.toFin q.z ≠ 0)
    (hx : v p.x / v p.z = v q.x / v q.z)
    (hy : v p.y / v p.z = -(v q.y / v q.z)) :
    Montgomery.toFin (PointAdd.reference p q).x = 0 ∧
    Montgomery.toFin (PointAdd.reference p q).z = 0 ∧
    Montgomery.toFin (PointAdd.reference p q).y ≠ 0 := by
  have pz : v p.z ≠ 0 := fun h => hpz ((PointDouble.view_eq_zero_iff _).mp h)
  have qz : v q.z ≠ 0 := fun h => hqz ((PointDouble.view_eq_zero_iff _).mp h)
  let x := v p.x / v p.z
  let y := v p.y / v p.z
  let t := v q.x / v q.z
  let u := v q.y / v q.z
  let k := (v p.z * v q.z)^2
  have hk : k ≠ 0 := pow_ne_zero 2 (mul_ne_zero pz qz)
  have hc : y^2 = x^3-3*x+b := by
    have h := PointDouble.curve_equation (PointAdd.doublePoint p) hp.1 hpz
    dsimp [PointAdd.doublePoint] at h
    dsimp only [x, y, b]
    field_simp
    linear_combination h
  have h2 : (2 : ZMod Fp.modulus) ≠ 0 := by decide +kernel
  have noRoot (r : ZMod Fp.modulus) : r^3-3*r+b ≠ 0 := by
    have h := EthLib.Cryptography.Secp256r1.cubic_ne_zero r
    have ha : Fp.toZMod EthLib.Cryptography.Secp256r1.a = -3 := by decide +kernel
    rw [ha] at h
    intro hr
    apply h
    linear_combination hr
  have hout := PointAdd.Distinct.inverse_output b x y h2 noRoot hc
  have vx : v (PointAdd.reference p q).x = k * PointAdd.Distinct.X b x y t u := by
    simp only [v, PointAdd.reference, PointDouble.view_add, PointDouble.view_sub,
      PointDouble.view_mul, show PointAdd.coefficient = PointDouble.coefficient from rfl,
      PointDouble.view_coefficient]
    dsimp [k, x, y, t, u, b, PointAdd.Distinct.X]
    field_simp
    ring
  have vy : v (PointAdd.reference p q).y = k * PointAdd.Distinct.Y b x y t u := by
    simp only [v, PointAdd.reference, PointDouble.view_add, PointDouble.view_sub,
      PointDouble.view_mul, show PointAdd.coefficient = PointDouble.coefficient from rfl,
      PointDouble.view_coefficient]
    dsimp [k, x, y, t, u, b, PointAdd.Distinct.Y]
    field_simp
    ring
  have vz : v (PointAdd.reference p q).z = k * PointAdd.Distinct.Z b x y t u := by
    simp only [v, PointAdd.reference, PointDouble.view_add, PointDouble.view_sub,
      PointDouble.view_mul, show PointAdd.coefficient = PointDouble.coefficient from rfl,
      PointDouble.view_coefficient]
    dsimp [k, x, y, t, u, b, PointAdd.Distinct.Z]
    field_simp
    ring
  have ht : t = x := hx.symm
  have hu : u = -y := by dsimp [u, y] at *; linear_combination hy
  rw [ht, hu] at vx vy vz
  exact ⟨(PointDouble.view_eq_zero_iff _).mp (by change v (PointAdd.reference p q).x = 0; rw [vx, hout.1, mul_zero]),
    (PointDouble.view_eq_zero_iff _).mp (by change v (PointAdd.reference p q).z = 0; rw [vz, hout.2.1, mul_zero]),
    fun h => (mul_ne_zero hk hout.2.2) (vy.symm.trans ((PointDouble.view_eq_zero_iff _).mpr h))⟩
end Crypto.P256.PointMul

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Fp Montgomery)

/-- Equivalent finite projective points have a finite sum. -/
theorem finite_same_z_ne_zero (p q : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hpz : Montgomery.toFin p.z ≠ 0)
    (hqz : Montgomery.toFin q.z ≠ 0)
    (hx : v p.x / v p.z = v q.x / v q.z)
    (hy : v p.y / v p.z = v q.y / v q.z) :
    Montgomery.toFin (PointAdd.reference p q).z ≠ 0 := by
  have pz : v p.z ≠ 0 := fun h => hpz ((PointDouble.view_eq_zero_iff _).mp h)
  have qz : v q.z ≠ 0 := fun h => hqz ((PointDouble.view_eq_zero_iff _).mp h)
  let k := v q.z / v p.z
  have hk : k ≠ 0 := div_ne_zero qz pz
  have qx : v q.x = k * v p.x := by
    have e := (div_eq_div_iff pz qz).mp hx
    dsimp only [k]
    field_simp
    linear_combination -e
  have qy : v q.y = k * v p.y := by
    have e := (div_eq_div_iff pz qz).mp hy
    dsimp only [k]
    field_simp
    linear_combination -e
  have qzscale : v q.z = k * v p.z := by dsimp only [k]; field_simp
  obtain ⟨_, _, vz⟩ := PointAdd.scaled_reference p q k qx qy qzscale
  change v (PointAdd.reference p q).z = k^2 * v (PointAdd.reference p p).z at vz
  have hs : v (PointAdd.reference p p).z ≠ 0 := by
    have h := finite_double_z_ne_zero p hp hpz
    have e := congrArg (fun r : PointDouble.Point Montgomery => v r.z) (PointAdd.reference_self p hp)
    intro hz
    apply h
    apply (PointDouble.view_eq_zero_iff _).mp
    exact e.symm.trans hz
  intro h
  have e := (PointDouble.view_eq_zero_iff _).mpr h
  change v (PointAdd.reference p q).z = 0 at e
  rw [vz] at e
  exact (mul_ne_zero (pow_ne_zero 2 hk) hs) e
end Crypto.P256.PointMul

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Fp Montgomery)
set_option maxHeartbeats 4000000
/-- Finite inputs with distinct affine X coordinates have a finite sum. -/
theorem finite_distinct_z_ne_zero (p q : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hq : PointAdd.validPoint q)
    (hpz : Montgomery.toFin p.z ≠ 0) (hqz : Montgomery.toFin q.z ≠ 0)
    (hd : v p.x / v p.z ≠ v q.x / v q.z) :
    Montgomery.toFin (PointAdd.reference p q).z ≠ 0 := by
  have pz : v p.z ≠ 0 := fun h => hpz ((PointDouble.view_eq_zero_iff _).mp h)
  have qz : v q.z ≠ 0 := fun h => hqz ((PointDouble.view_eq_zero_iff _).mp h)
  let x := v p.x / v p.z
  let y := v p.y / v p.z
  let t := v q.x / v q.z
  let u := v q.y / v q.z
  let k := (v p.z * v q.z)^2
  have hk : k ≠ 0 := pow_ne_zero 2 (mul_ne_zero pz qz)
  have h1 : y^2 = x^3-3*x+b := by
    have h := PointDouble.curve_equation (PointAdd.doublePoint p) hp.1 hpz
    dsimp [PointAdd.doublePoint] at h
    dsimp only [x, y, b]
    field_simp
    linear_combination h
  have h2c : u^2 = t^3-3*t+b := by
    have h := PointDouble.curve_equation (PointAdd.doublePoint q) hq.1 hqz
    dsimp [PointAdd.doublePoint] at h
    dsimp only [t, u, b]
    field_simp
    linear_combination h
  have h2 : (2 : ZMod Fp.modulus) ≠ 0 := by decide +kernel
  have noRoot (r : ZMod Fp.modulus) : r^3-3*r+b ≠ 0 := by
    have h := EthLib.Cryptography.Secp256r1.cubic_ne_zero r
    have ha : Fp.toZMod EthLib.Cryptography.Secp256r1.a = -3 := by decide +kernel
    rw [ha] at h
    intro hr
    apply h
    linear_combination hr
  have hZ := PointAdd.Distinct.z_ne_zero b x y t u h2 noRoot hd h1 h2c
  have vz : v (PointAdd.reference p q).z = k * PointAdd.Distinct.Z b x y t u := by
    simp only [v, PointAdd.reference, PointDouble.view_add, PointDouble.view_sub,
      PointDouble.view_mul, show PointAdd.coefficient = PointDouble.coefficient from rfl,
      PointDouble.view_coefficient]
    dsimp [k, x, y, t, u, b, PointAdd.Distinct.Z]
    field_simp
    ring
  intro h
  have e := (PointDouble.view_eq_zero_iff _).mpr h
  change v (PointAdd.reference p q).z = 0 at e
  rw [vz] at e
  exact (mul_ne_zero hk hZ) e
end Crypto.P256.PointMul

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Montgomery)
set_option maxHeartbeats 4000000
/-- A zero output denominator from valid inputs is a genuine infinity. -/
theorem add_infinity_coordinates (p q : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hq : PointAdd.validPoint q)
    (hz : Montgomery.toFin (PointAdd.reference p q).z = 0) :
    Montgomery.toFin (PointAdd.reference p q).x = 0 ∧
    Montgomery.toFin (PointAdd.reference p q).y ≠ 0 := by
  by_cases hpz : Montgomery.toFin p.z = 0
  · by_cases hqz : Montgomery.toFin q.z = 0
    · have h := infinities_add_coordinates p q hp hq hpz hqz
      exact ⟨h.1, h.2.2⟩
    · exact False.elim (infinity_add_finite_z_ne_zero p q hp hq hpz hqz hz)
  · by_cases hqz : Montgomery.toFin q.z = 0
    · have h := infinity_add_finite_z_ne_zero q p hq hp hqz hpz
      rw [PointAdd.reference_comm] at h
      exact False.elim (h hz)
    · by_cases hx : v p.x / v p.z = v q.x / v q.z
      · have pz : v p.z ≠ 0 := fun h => hpz ((PointDouble.view_eq_zero_iff _).mp h)
        have qz : v q.z ≠ 0 := fun h => hqz ((PointDouble.view_eq_zero_iff _).mp h)
        have h1 := PointDouble.curve_equation (PointAdd.doublePoint p) hp.1 hpz
        have h2 := PointDouble.curve_equation (PointAdd.doublePoint q) hq.1 hqz
        dsimp [PointAdd.doublePoint] at h1 h2
        have e1 : (v p.y / v p.z)^2 = (v p.x / v p.z)^3 - 3*(v p.x / v p.z) + b := by
          dsimp [b]; field_simp; linear_combination h1
        have e2 : (v q.y / v q.z)^2 = (v q.x / v q.z)^3 - 3*(v q.x / v q.z) + b := by
          dsimp [b]; field_simp; linear_combination h2
        have e : (v p.y / v p.z)^2 = (v q.y / v q.z)^2 := by rw [e1, e2, hx]
        have hprod : (v p.y / v p.z - v q.y / v q.z) * (v p.y / v p.z + v q.y / v q.z) = 0 := by
          linear_combination e
        rcases mul_eq_zero.mp hprod with hs | hi
        · exact False.elim (finite_same_z_ne_zero p q hp hpz hqz hx (sub_eq_zero.mp hs) hz)
        · have hi' : v p.y / v p.z = -(v q.y / v q.z) := by linear_combination hi
          have h := finite_inverse_coordinates p q hp hpz hqz hx hi'
          exact ⟨h.1, h.2.2⟩
      · exact False.elim (finite_distinct_z_ne_zero p q hp hq hpz hqz hx hz)
end Crypto.P256.PointMul
