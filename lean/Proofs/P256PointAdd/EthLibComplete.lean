import Proofs.P256PointAdd.Distinct
namespace Crypto.P256.PointAdd
open EthLib.Cryptography.Secp256r1 (Fp Montgomery)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
private abbrev v := Crypto.P256.PointDouble.view
private abbrev b : ZMod Fp.modulus := Fp.toZMod EthLib.Cryptography.Secp256r1.b

theorem finite_add_distinct (p q : Point Montgomery) (hp : validPoint p) (hq : validPoint q)
    (hpz : Montgomery.toFin p.z ≠ 0) (hqz : Montgomery.toFin q.z ≠ 0)
    (hd : v p.x / v p.z ≠ v q.x / v q.z) :
    ethlibPoint (reference p q) = ethlibPoint p + ethlibPoint q := by
  have pz : v p.z ≠ 0 := fun h => hpz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  have qz : v q.z ≠ 0 := fun h => hqz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  let x := v p.x / v p.z
  let y := v p.y / v p.z
  let t := v q.x / v q.z
  let w := v q.y / v q.z
  let k := (v p.z * v q.z)^2
  have hk : k ≠ 0 := pow_ne_zero 2 (mul_ne_zero pz qz)
  have h1 : y^2 = x^3-3*x+b := by
    have h := Crypto.P256.PointDouble.curve_equation (doublePoint p) hp.1 hpz
    dsimp [doublePoint] at h
    dsimp only [x, y, b]
    field_simp
    linear_combination h
  have h2c : w^2 = t^3-3*t+b := by
    have h := Crypto.P256.PointDouble.curve_equation (doublePoint q) hq.1 hqz
    dsimp [doublePoint] at h
    dsimp only [t, w, b]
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
  have hZ : Distinct.Z b x y t w ≠ 0 := Distinct.z_ne_zero b x y t w h2 noRoot hd h1 h2c
  have vx : v (reference p q).x = k * Distinct.X b x y t w := by
    simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, show coefficient = Crypto.P256.PointDouble.coefficient from rfl,
      Crypto.P256.PointDouble.view_coefficient]
    dsimp [k, x, y, t, w, b, Distinct.X]
    field_simp
    ring
  have vy : v (reference p q).y = k * Distinct.Y b x y t w := by
    simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, show coefficient = Crypto.P256.PointDouble.coefficient from rfl,
      Crypto.P256.PointDouble.view_coefficient]
    dsimp [k, x, y, t, w, b, Distinct.Y]
    field_simp
    ring
  have vz : v (reference p q).z = k * Distinct.Z b x y t w := by
    simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, show coefficient = Crypto.P256.PointDouble.coefficient from rfl,
      Crypto.P256.PointDouble.view_coefficient]
    dsimp [k, x, y, t, w, b, Distinct.Z]
    field_simp
    ring
  have hout : Montgomery.toFin (reference p q).z ≠ 0 := by
    intro h
    have e := (Crypto.P256.PointDouble.view_eq_zero_iff _).mpr h
    change v (reference p q).z = 0 at e
    rw [vz] at e
    exact (mul_ne_zero hk hZ) e
  have hxf : Montgomery.toFin p.x * Fp.inv (Montgomery.toFin p.z) ≠
      Montgomery.toFin q.x * Fp.inv (Montgomery.toFin q.z) := by
    intro h
    apply hd
    have e := congrArg Fp.toZMod h
    simpa [Crypto.P256.PointDouble.view_affine, v] using e
  rw [show ethlibPoint (reference p q) = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hout]
  rw [show ethlibPoint p = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hpz]
  rw [show ethlibPoint q = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hqz]
  change _ = EthLib.Cryptography.ShortWeierstrass.Point.add _ _
  simp only [EthLib.Cryptography.ShortWeierstrass.Point.add, doublePoint, if_neg hxf,
    show (EthLib.Cryptography.ShortWeierstrass.Params.inv : Fp → Fp) = Fp.inv from rfl]
  apply congrArg₂ EthLib.Cryptography.ShortWeierstrass.Point.affine
  all_goals apply Fp.toZMod.injective
  all_goals simp only [map_sub, map_mul, map_add, Fp.toZMod_inv, ← div_eq_mul_inv]
  · change v (reference p q).x / v (reference p q).z = ((w-y)/(t-x))*((w-y)/(t-x))-x-t
    rw [vx, vz, mul_div_mul_left _ _ hk]
    have hdx : t-x ≠ 0 := sub_ne_zero.mpr hd.symm
    simpa [pow_two] using Distinct.x_formula b x y t w hdx hZ h1 h2c
  · change v (reference p q).y / v (reference p q).z = ((w-y)/(t-x))*(x-(((w-y)/(t-x))*((w-y)/(t-x))-x-t))-y
    rw [vy, vz, mul_div_mul_left _ _ hk]
    have hdx : t-x ≠ 0 := sub_ne_zero.mpr hd.symm
    simpa [pow_two] using Distinct.y_formula b x y t w hdx hZ h1 h2c
/-- The complete homogeneous addition formula agrees with EthLib group addition
    for valid projective representatives, including infinity and inverses. -/
theorem reference_eq_ethlib_add (p q : Point Montgomery) (hp : validPoint p) (hq : validPoint q) :
    ethlibPoint (reference p q) = ethlibPoint p + ethlibPoint q := by
  by_cases hpz : Montgomery.toFin p.z = 0
  · by_cases hqz : Montgomery.toFin q.z = 0
    · exact infinity_add_infinity p q hp hq hpz hqz
    · exact infinity_add_finite p q hp hq hpz hqz
  · by_cases hqz : Montgomery.toFin q.z = 0
    · exact finite_add_infinity p q hp hq hpz hqz
    · by_cases hx : v p.x / v p.z = v q.x / v q.z
      · have pz : v p.z ≠ 0 := fun h => hpz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
        have qz : v q.z ≠ 0 := fun h => hqz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
        have h1 := Crypto.P256.PointDouble.curve_equation (doublePoint p) hp.1 hpz
        have h2 := Crypto.P256.PointDouble.curve_equation (doublePoint q) hq.1 hqz
        dsimp [doublePoint] at h1 h2
        have e1 : (v p.y / v p.z)^2 = (v p.x / v p.z)^3 - 3*(v p.x / v p.z) + b := by
          dsimp [b]; field_simp; linear_combination h1
        have e2 : (v q.y / v q.z)^2 = (v q.x / v q.z)^3 - 3*(v q.x / v q.z) + b := by
          dsimp [b]; field_simp; linear_combination h2
        have e : (v p.y / v p.z)^2 = (v q.y / v q.z)^2 := by rw [e1, e2, hx]
        have hprod : (v p.y / v p.z - v q.y / v q.z) * (v p.y / v p.z + v q.y / v q.z) = 0 := by
          linear_combination e
        rcases mul_eq_zero.mp hprod with hs | hi
        · exact finite_add_same p q hp hpz hqz hx (sub_eq_zero.mp hs)
        · apply finite_add_inverse p q hpz hqz hx
          linear_combination hi
      · exact finite_add_distinct p q hp hq hpz hqz hx

end Crypto.P256.PointAdd
