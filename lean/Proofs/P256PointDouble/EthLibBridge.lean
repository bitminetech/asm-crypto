import Reference.P256PointDoubleEthLib
import Proofs.P256PointDouble.Homogeneous

namespace Crypto.P256.PointDouble

open EthLib.Cryptography.Secp256r1 (Fp Montgomery)
open Homogeneous

set_option maxHeartbeats 4000000

def view (x : Montgomery) : ZMod Fp.modulus := Fp.toZMod (Montgomery.toFin x)

@[simp] theorem view_add (x y : Montgomery) : view (Montgomery.add x y) = view x + view y := by
  change Fp.toZMod (Montgomery.toFin (x + y)) = _
  rw [Montgomery.toFin_add]
  simp [view]

@[simp] theorem view_sub (x y : Montgomery) : view (Montgomery.sub x y) = view x - view y := by
  change Fp.toZMod (Montgomery.toFin (x - y)) = _
  rw [Montgomery.toFin_sub]
  simp [view]

@[simp] theorem view_mul (x y : Montgomery) : view (Montgomery.mul x y) = view x * view y := by
  change Fp.toZMod (Montgomery.toFin (x * y)) = _
  rw [Montgomery.toFin_mul]
  simp [view]

@[simp] theorem view_coefficient : view coefficient = Fp.toZMod EthLib.Cryptography.Secp256r1.b := by
  simp [view, coefficient, EthLib.Cryptography.Secp256r1.b, Montgomery.toFin_ofFin]

theorem view_ref_x (p : Point Montgomery) :
    view (reference p).x = X (Fp.toZMod EthLib.Cryptography.Secp256r1.b) (view p.x) (view p.y) (view p.z) := by
  simp [reference, X]

theorem view_ref_y (p : Point Montgomery) :
    view (reference p).y = Y (Fp.toZMod EthLib.Cryptography.Secp256r1.b) (view p.x) (view p.y) (view p.z) := by
  simp [reference, Y]

theorem view_ref_z (p : Point Montgomery) :
    view (reference p).z = Z (view p.y) (view p.z) := by
  simp only [reference, view_add, view_mul, Z]
  ring

theorem view_eq_zero_iff (x : Montgomery) : view x = 0 ↔ Montgomery.toFin x = 0 := by
  change Fp.toZMod (Montgomery.toFin x) = Fp.toZMod 0 ↔ _
  exact Fp.toZMod.injective.eq_iff

theorem curve_equation (p : Point Montgomery) (hv : validPoint p)
    (hz : Montgomery.toFin p.z ≠ 0) :
    (view p.y)^2 * view p.z = (view p.x)^3 - 3 * view p.x * (view p.z)^2 +
      Fp.toZMod EthLib.Cryptography.Secp256r1.b * (view p.z)^3 := by
  have he := (validPoint_iff_curve_equation p hz).mp hv
  have ha0 : EthLib.Cryptography.Secp256r1.a ≠ 0 := by decide +kernel
  simp only [EthLib.Cryptography.ShortWeierstrass.Point.rhs,
    show (EthLib.Cryptography.ShortWeierstrass.Params.a : Fp) = EthLib.Cryptography.Secp256r1.a from rfl,
    show (EthLib.Cryptography.ShortWeierstrass.Params.b : Fp) = EthLib.Cryptography.Secp256r1.b from rfl,
    if_neg ha0] at he
  have cast := congrArg Fp.toZMod he
  have hza : view p.z ≠ 0 := fun h => hz ((view_eq_zero_iff p.z).mp h)
  have ha : Fp.toZMod EthLib.Cryptography.Secp256r1.a = -3 := by decide +kernel
  simp only [map_mul, map_add, Fp.toZMod_inv, ha] at cast
  change (view p.y * (view p.z)⁻¹) * (view p.y * (view p.z)⁻¹) =
    (view p.x * (view p.z)⁻¹) * (view p.x * (view p.z)⁻¹) * (view p.x * (view p.z)⁻¹) +
      -3 * (view p.x * (view p.z)⁻¹) + Fp.toZMod EthLib.Cryptography.Secp256r1.b at cast
  field_simp at cast
  linear_combination cast

theorem view_affine (x z : Montgomery) :
    Fp.toZMod (Montgomery.toFin x * Fp.inv (Montgomery.toFin z)) = view x / view z := by
  simp only [map_mul, Fp.toZMod_inv, div_eq_mul_inv, view]

theorem ref_z_zero (p : Point Montgomery) (h : view p.y = 0 ∨ view p.z = 0) :
    Montgomery.toFin (reference p).z = 0 := by
  apply (view_eq_zero_iff _).mp
  rw [view_ref_z]
  rcases h with hy | hz
  · simp [Z, hy]
  · simp [Z, hz]

theorem infinity_double (p : Point Montgomery) (hz : Montgomery.toFin p.z = 0) :
    ethlibPoint (reference p) = ethlibPoint p + ethlibPoint p := by
  have hzv : view p.z = 0 := (view_eq_zero_iff p.z).mpr hz
  rw [ethlibPoint_infinity _ (ref_z_zero p (Or.inr hzv)), ethlibPoint_infinity p hz]
  rfl

theorem zero_y_double (p : Point Montgomery) (hy : Montgomery.toFin p.y = 0)
    (hz : Montgomery.toFin p.z ≠ 0) :
    ethlibPoint (reference p) = ethlibPoint p + ethlibPoint p := by
  have hyv : view p.y = 0 := (view_eq_zero_iff p.y).mpr hy
  rw [ethlibPoint_infinity _ (ref_z_zero p (Or.inl hyv)), ethlibPoint_affine p hz]
  change _ = EthLib.Cryptography.ShortWeierstrass.Point.add _ _
  simp [hy, EthLib.Cryptography.ShortWeierstrass.Point.add]

theorem finite_double (p : Point Montgomery) (hv : validPoint p)
    (hy : Montgomery.toFin p.y ≠ 0) (hz : Montgomery.toFin p.z ≠ 0) :
    ethlibPoint (reference p) = ethlibPoint p + ethlibPoint p := by
  have hyv : view p.y ≠ 0 := fun h => hy ((view_eq_zero_iff _).mp h)
  have hzv : view p.z ≠ 0 := fun h => hz ((view_eq_zero_iff _).mp h)
  have h2 : (2 : ZMod Fp.modulus) ≠ 0 := by decide +kernel
  have h8 : (8 : ZMod Fp.modulus) ≠ 0 := by decide +kernel
  have hzr : Montgomery.toFin (reference p).z ≠ 0 := by
    intro h
    have hvz := (view_eq_zero_iff _).mpr h
    rw [view_ref_z] at hvz
    exact (mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 3 hyv)) hzv) hvz
  have hne : Montgomery.toFin p.y * Fp.inv (Montgomery.toFin p.z) ≠
      -(Montgomery.toFin p.y * Fp.inv (Montgomery.toFin p.z)) := by
    intro h
    have e := congrArg Fp.toZMod h
    rw [map_neg, view_affine] at e
    have zero : 2 * (view p.y / view p.z) = 0 := by linear_combination e
    exact (mul_ne_zero h2 (div_ne_zero hyv hzv)) zero
  rw [ethlibPoint_affine _ hzr, ethlibPoint_affine p hz]
  change _ = EthLib.Cryptography.ShortWeierstrass.Point.add _ _
  have ha0 : EthLib.Cryptography.Secp256r1.a ≠ 0 := by decide +kernel
  simp only [EthLib.Cryptography.ShortWeierstrass.Point.add, ↓reduceIte, if_neg hne,
    show (EthLib.Cryptography.ShortWeierstrass.Params.a : Fp) = EthLib.Cryptography.Secp256r1.a from rfl,
    show (EthLib.Cryptography.ShortWeierstrass.Params.inv : Fp → Fp) = Fp.inv from rfl,
    if_neg ha0]
  have vh (a : Montgomery) : Fp.toZMod (Montgomery.toFin a) = view a := rfl
  have ha : Fp.toZMod EthLib.Cryptography.Secp256r1.a = -3 := by decide +kernel
  have htwo : Fp.toZMod (2 : Fp) = 2 := by decide +kernel
  have hthree : Fp.toZMod (3 : Fp) = 3 := by decide +kernel
  have hs : (3 * (view p.x / view p.z) * (view p.x / view p.z) - 3) /
      (2 * (view p.y / view p.z)) =
      (3 * (view p.x)^2 - 3 * (view p.z)^2) / (2 * view p.y * view p.z) := by
    field_simp
  apply congrArg₂ EthLib.Cryptography.ShortWeierstrass.Point.affine
  all_goals apply Fp.toZMod.injective
  all_goals simp only [map_sub, map_mul, map_add, Fp.toZMod_inv, vh, ha, htwo, hthree,
    ← div_eq_mul_inv, ← sub_eq_add_neg, hs, view_ref_x, view_ref_y, view_ref_z]
  · have h := x_formula (Fp.toZMod EthLib.Cryptography.Secp256r1.b)
      (view p.x) (view p.y) (view p.z) h2 hyv hzv (curve_equation p hv hz)
    linear_combination h
  · have h := y_formula (Fp.toZMod EthLib.Cryptography.Secp256r1.b)
      (view p.x) (view p.y) (view p.z) h2 hyv hzv (curve_equation p hv hz)
    linear_combination h

/-- Algorithm 6 agrees with EthLib SEC 1 addition on the declared projective
    domain, including every representation of infinity and the zero-y case. -/
theorem reference_eq_ethlib_double (p : Point Montgomery) (hv : validPoint p) :
    ethlibPoint (reference p) = ethlibPoint p + ethlibPoint p := by
  by_cases hz : Montgomery.toFin p.z = 0
  · exact infinity_double p hz
  · by_cases hy : Montgomery.toFin p.y = 0
    · exact zero_y_double p hy hz
    · exact finite_double p hv hy hz

end Crypto.P256.PointDouble
