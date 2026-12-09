import Reference.P256PointAdd
import Proofs.P256PointAdd.NoRoots
import Proofs.P256PointDouble.EthLibBridge

namespace Crypto.P256.PointAdd

open EthLib.Cryptography.Secp256r1 (Fp Montgomery)

set_option maxHeartbeats 1000000

def doublePoint (p : Point Montgomery) : Crypto.P256.PointDouble.Point Montgomery :=
  ⟨p.x, p.y, p.z⟩

def ethlibPoint (p : Point Montgomery) : EthLib.Cryptography.Secp256r1.Point :=
  Crypto.P256.PointDouble.ethlibPoint (doublePoint p)

def validPoint (p : Point Montgomery) : Prop :=
  Crypto.P256.PointDouble.validPoint (doublePoint p) ∧
    (Montgomery.toFin p.z = 0 → Montgomery.toFin p.x = 0 ∧ Montgomery.toFin p.y ≠ 0)

/-- Every finite curve point has nonzero Y. -/
theorem finite_y_ne_zero (p : Point Montgomery) (h : validPoint p)
    (hz : Montgomery.toFin p.z ≠ 0) : Montgomery.toFin p.y ≠ 0 := by
  intro hy
  have hyv := (Crypto.P256.PointDouble.view_eq_zero_iff p.y).mpr hy
  have hzv : Crypto.P256.PointDouble.view p.z ≠ 0 :=
    fun h => hz ((Crypto.P256.PointDouble.view_eq_zero_iff p.z).mp h)
  have hc := Crypto.P256.PointDouble.curve_equation (doublePoint p) h.1 hz
  dsimp [doublePoint] at hc
  have ha : Fp.toZMod EthLib.Cryptography.Secp256r1.a = -3 := by decide +kernel
  apply EthLib.Cryptography.Secp256r1.cubic_ne_zero
    (Crypto.P256.PointDouble.view p.x / Crypto.P256.PointDouble.view p.z)
  rw [ha]
  rw [hyv] at hc
  field_simp
  linear_combination -hc

private theorem view_injective : Function.Injective Crypto.P256.PointDouble.view := by
  intro a b h
  apply Montgomery.toFin_injective
  apply Fp.toZMod.injective
  exact h

private theorem point_ext {a b : Crypto.P256.PointDouble.Point Montgomery}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

/-- Algorithm 4 specializes to Algorithm 6 on equal inputs. -/
theorem reference_self (p : Point Montgomery) (hv : validPoint p) :
    doublePoint (reference p p) = Crypto.P256.PointDouble.reference (doublePoint p) := by
  apply point_ext <;> apply view_injective
  all_goals simp only [doublePoint, reference, Crypto.P256.PointDouble.reference,
    Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
    Crypto.P256.PointDouble.view_mul]
  all_goals change _ = _
  all_goals rw [show coefficient = Crypto.P256.PointDouble.coefficient from rfl]
  · ring
  · ring
  · by_cases hz : Montgomery.toFin p.z = 0
    · have hzv := (Crypto.P256.PointDouble.view_eq_zero_iff p.z).mpr hz
      have hxv := (Crypto.P256.PointDouble.view_eq_zero_iff p.x).mpr (hv.2 hz).1
      simp [hzv, hxv]
    · have hc := Crypto.P256.PointDouble.curve_equation (doublePoint p) hv.1 hz
      dsimp [doublePoint] at hc
      rw [Crypto.P256.PointDouble.view_coefficient]
      linear_combination -6 * Crypto.P256.PointDouble.view p.y * hc

/-- The equal-input case agrees with EthLib on the curve. -/
theorem reference_self_eq_ethlib (p : Point Montgomery) (h : validPoint p) :
    ethlibPoint (reference p p) = ethlibPoint p + ethlibPoint p := by
  unfold ethlibPoint
  rw [reference_self p h]
  exact Crypto.P256.PointDouble.reference_eq_ethlib_double (doublePoint p) h.1

private abbrev v := Crypto.P256.PointDouble.view

theorem infinity_add_finite (p q : Point Montgomery) (hp : validPoint p)
    (hq : validPoint q) (hpz : Montgomery.toFin p.z = 0)
    (hqz : Montgomery.toFin q.z ≠ 0) :
    ethlibPoint (reference p q) = ethlibPoint p + ethlibPoint q := by
  have px : v p.x = 0 := (Crypto.P256.PointDouble.view_eq_zero_iff _).mpr (hp.2 hpz).1
  have pz : v p.z = 0 := (Crypto.P256.PointDouble.view_eq_zero_iff _).mpr hpz
  have py : v p.y ≠ 0 := fun h => (hp.2 hpz).2 ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  have qy : v q.y ≠ 0 := fun h => finite_y_ne_zero q hq hqz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  have qz : v q.z ≠ 0 := fun h => hqz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  have vx : v (reference p q).x = (v p.y)^2 * v q.y * v q.x := by
    simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, px, pz]; ring
  have vy : v (reference p q).y = (v p.y)^2 * v q.y * v q.y := by
    simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, px, pz]; ring
  have vz : v (reference p q).z = (v p.y)^2 * v q.y * v q.z := by
    simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, px, pz]; ring
  have hrz : Montgomery.toFin (reference p q).z ≠ 0 := by
    intro h
    have hz := (Crypto.P256.PointDouble.view_eq_zero_iff _).mpr h
    change v (reference p q).z = 0 at hz
    rw [vz] at hz
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 py) qy) qz) hz
  rw [show ethlibPoint (reference p q) = .affine _ _ from
    Crypto.P256.PointDouble.ethlibPoint_affine _ hrz]
  rw [show ethlibPoint p = .infinity from Crypto.P256.PointDouble.ethlibPoint_infinity _ hpz]
  rw [show ethlibPoint q = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hqz]
  change _ = EthLib.Cryptography.ShortWeierstrass.Point.add _ _
  simp only [EthLib.Cryptography.ShortWeierstrass.Point.add]
  apply congrArg₂ EthLib.Cryptography.ShortWeierstrass.Point.affine
  all_goals apply Fp.toZMod.injective
  all_goals simp only [map_mul, Fp.toZMod_inv, ← div_eq_mul_inv]
  · change v (reference p q).x / v (reference p q).z = v q.x / v q.z
    rw [vx, vz]; field_simp
  · change v (reference p q).y / v (reference p q).z = v q.y / v q.z
    rw [vy, vz]; field_simp

/-- The complete formula is symmetric in its two inputs. -/
theorem reference_comm (p q : Point Montgomery) : reference p q = reference q p := by
  have same : doublePoint (reference p q) = doublePoint (reference q p) := by
    apply point_ext <;> apply view_injective
    all_goals simp only [doublePoint, reference, Crypto.P256.PointDouble.view_add,
      Crypto.P256.PointDouble.view_sub, Crypto.P256.PointDouble.view_mul]
    all_goals ring
  cases pqr : reference p q with
  | mk x y z =>
    cases qpr : reference q p with
    | mk a b c =>
      simp only [pqr, qpr, doublePoint] at same
      cases same
      rfl

theorem finite_add_infinity (p q : Point Montgomery) (hp : validPoint p)
    (hq : validPoint q) (hpz : Montgomery.toFin p.z ≠ 0)
    (hqz : Montgomery.toFin q.z = 0) :
    ethlibPoint (reference p q) = ethlibPoint p + ethlibPoint q := by
  rw [reference_comm]
  rw [infinity_add_finite q p hq hp hqz hpz]
  change EthLib.Cryptography.ShortWeierstrass.Point.add _ _ =
    EthLib.Cryptography.ShortWeierstrass.Point.add _ _
  rw [show ethlibPoint q = .infinity from Crypto.P256.PointDouble.ethlibPoint_infinity _ hqz]
  rw [show ethlibPoint p = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hpz]
  simp [EthLib.Cryptography.ShortWeierstrass.Point.add]

theorem infinity_add_infinity (p q : Point Montgomery) (hp : validPoint p)
    (hq : validPoint q) (hpz : Montgomery.toFin p.z = 0)
    (hqz : Montgomery.toFin q.z = 0) :
    ethlibPoint (reference p q) = ethlibPoint p + ethlibPoint q := by
  have px := (Crypto.P256.PointDouble.view_eq_zero_iff p.x).mpr (hp.2 hpz).1
  have qx := (Crypto.P256.PointDouble.view_eq_zero_iff q.x).mpr (hq.2 hqz).1
  have pz := (Crypto.P256.PointDouble.view_eq_zero_iff p.z).mpr hpz
  have qz := (Crypto.P256.PointDouble.view_eq_zero_iff q.z).mpr hqz
  have hz : Montgomery.toFin (reference p q).z = 0 := by
    apply (Crypto.P256.PointDouble.view_eq_zero_iff _).mp
    simp only [reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, px, qx, pz, qz]
    ring
  rw [show ethlibPoint (reference p q) = .infinity from Crypto.P256.PointDouble.ethlibPoint_infinity _ hz]
  rw [show ethlibPoint p = .infinity from Crypto.P256.PointDouble.ethlibPoint_infinity _ hpz]
  rw [show ethlibPoint q = .infinity from Crypto.P256.PointDouble.ethlibPoint_infinity _ hqz]
  rfl

/-- Distinct inverse points add to infinity in both representations. -/
theorem finite_add_inverse (p q : Point Montgomery)
    (hpz : Montgomery.toFin p.z ≠ 0) (hqz : Montgomery.toFin q.z ≠ 0)
    (hx : v p.x / v p.z = v q.x / v q.z)
    (hy : v p.y / v p.z = -(v q.y / v q.z)) :
    ethlibPoint (reference p q) = ethlibPoint p + ethlibPoint q := by
  have pz : v p.z ≠ 0 := fun h => hpz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  have qz : v q.z ≠ 0 := fun h => hqz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  have hxc : v p.x * v q.z = v q.x * v p.z := by
    exact (div_eq_div_iff pz qz).mp hx
  have hyc : v p.y * v q.z = -(v q.y * v p.z) := by
    have e : v p.y / v p.z = (-v q.y) / v q.z := by simpa only [neg_div] using hy
    have e := (div_eq_div_iff pz qz).mp e
    simpa only [neg_mul] using e
  have hxy : v p.x * v q.y + v p.y * v q.x = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right qz
    linear_combination v q.y * hxc + v q.x * hyc
  have hyz : v p.y * v q.z + v p.z * v q.y = 0 := by linear_combination hyc
  have hz : Montgomery.toFin (reference p q).z = 0 := by
    apply (Crypto.P256.PointDouble.view_eq_zero_iff _).mp
    simp only [reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul]
    change _ = 0
    linear_combination (v p.y * v q.y - 3 * ((v p.x * v q.z + v p.z * v q.x) -
      v coefficient * (v p.z * v q.z))) * hyz +
      (3 * v p.x * v q.x - 3 * v p.z * v q.z) * hxy
  rw [show ethlibPoint (reference p q) = .infinity from Crypto.P256.PointDouble.ethlibPoint_infinity _ hz]
  rw [show ethlibPoint p = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hpz]
  rw [show ethlibPoint q = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hqz]
  change _ = EthLib.Cryptography.ShortWeierstrass.Point.add _ _
  have hxf : Montgomery.toFin p.x * Fp.inv (Montgomery.toFin p.z) =
      Montgomery.toFin q.x * Fp.inv (Montgomery.toFin q.z) := by
    apply Fp.toZMod.injective
    simpa [Crypto.P256.PointDouble.view_affine, v] using hx
  have hyf : Montgomery.toFin q.y * Fp.inv (Montgomery.toFin q.z) =
      -(Montgomery.toFin p.y * Fp.inv (Montgomery.toFin p.z)) := by
    apply Fp.toZMod.injective
    simp only [map_neg, Crypto.P256.PointDouble.view_affine]
    change v q.y / v q.z = -(v p.y / v p.z)
    linear_combination hy
  simp [EthLib.Cryptography.ShortWeierstrass.Point.add, doublePoint, hxf, hyf]

/-- The all-zero tuple must not be admitted as projective infinity. -/
theorem zero_tuple_add_finite_counterexample (q : Point Montgomery)
    (hq : Montgomery.toFin q.z ≠ 0) :
    ethlibPoint (reference ⟨0, 0, 0⟩ q) ≠
      ethlibPoint ⟨0, 0, 0⟩ + ethlibPoint q := by
  have hz : Montgomery.toFin (reference ⟨0, 0, 0⟩ q).z = 0 := by
    apply (Crypto.P256.PointDouble.view_eq_zero_iff _).mp
    simp only [reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul]
    simp [Crypto.P256.PointDouble.view, Montgomery.toFin_zero]
  rw [show ethlibPoint (reference ⟨0, 0, 0⟩ q) = .infinity from
    Crypto.P256.PointDouble.ethlibPoint_infinity _ hz]
  rw [show ethlibPoint ⟨0, 0, 0⟩ = .infinity from
    Crypto.P256.PointDouble.ethlibPoint_infinity _ Montgomery.toFin_zero]
  rw [show ethlibPoint q = .affine _ _ from
    Crypto.P256.PointDouble.ethlibPoint_affine _ hq]
  change _ ≠ EthLib.Cryptography.ShortWeierstrass.Point.add _ _
  simp [EthLib.Cryptography.ShortWeierstrass.Point.add]

theorem scaled_reference (p q : Point Montgomery) (k : ZMod Fp.modulus)
    (qx : v q.x = k * v p.x) (qy : v q.y = k * v p.y) (qz : v q.z = k * v p.z) :
    v (reference p q).x = k^2 * v (reference p p).x ∧
    v (reference p q).y = k^2 * v (reference p p).y ∧
    v (reference p q).z = k^2 * v (reference p p).z := by
  constructor
  · simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, qx, qy, qz]; ring
  constructor
  · simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, qx, qy, qz]; ring
  · simp only [v, reference, Crypto.P256.PointDouble.view_add, Crypto.P256.PointDouble.view_sub,
      Crypto.P256.PointDouble.view_mul, qx, qy, qz]; ring
theorem finite_add_same (p q : Point Montgomery) (hp : validPoint p)
    (hpz : Montgomery.toFin p.z ≠ 0) (hqz : Montgomery.toFin q.z ≠ 0)
    (hx : v p.x / v p.z = v q.x / v q.z)
    (hy : v p.y / v p.z = v q.y / v q.z) :
    ethlibPoint (reference p q) = ethlibPoint p + ethlibPoint q := by
  have pz : v p.z ≠ 0 := fun h => hpz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  have qz : v q.z ≠ 0 := fun h => hqz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
  have py : v p.y ≠ 0 := fun h => finite_y_ne_zero p hp hpz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mp h)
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
  obtain ⟨vx, vy, vz⟩ := scaled_reference p q k qx qy qzscale
  have hs : v (reference p p).z = 8 * (v p.y)^3 * v p.z := by
    have e := congrArg (fun r : Crypto.P256.PointDouble.Point Montgomery => v r.z) (reference_self p hp)
    change v (reference p p).z = Crypto.P256.PointDouble.view (Crypto.P256.PointDouble.reference (doublePoint p)).z at e
    rw [Crypto.P256.PointDouble.view_ref_z] at e
    simpa [doublePoint, Crypto.P256.PointDouble.Homogeneous.Z] using e
  have h8 : (8 : ZMod Fp.modulus) ≠ 0 := by decide +kernel
  have hz : v (reference p p).z ≠ 0 := by rw [hs]; exact mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 3 py)) pz
  have hself : Montgomery.toFin (reference p p).z ≠ 0 := fun h => hz ((Crypto.P256.PointDouble.view_eq_zero_iff _).mpr h)
  have hout : Montgomery.toFin (reference p q).z ≠ 0 := by
    intro h
    have e := (Crypto.P256.PointDouble.view_eq_zero_iff _).mpr h
    change v (reference p q).z = 0 at e
    rw [vz] at e
    exact (mul_ne_zero (pow_ne_zero 2 hk) hz) e
  have hpoint : ethlibPoint q = ethlibPoint p := by
    rw [show ethlibPoint q = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hqz]
    rw [show ethlibPoint p = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hpz]
    apply congrArg₂ EthLib.Cryptography.ShortWeierstrass.Point.affine
    all_goals apply Fp.toZMod.injective
    all_goals simp only [map_mul, Fp.toZMod_inv, ← div_eq_mul_inv]
    · change v q.x / v q.z = v p.x / v p.z; exact hx.symm
    · change v q.y / v q.z = v p.y / v p.z; exact hy.symm
  rw [hpoint, ← reference_self_eq_ethlib p hp]
  rw [show ethlibPoint (reference p q) = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hout]
  rw [show ethlibPoint (reference p p) = .affine _ _ from Crypto.P256.PointDouble.ethlibPoint_affine _ hself]
  apply congrArg₂ EthLib.Cryptography.ShortWeierstrass.Point.affine
  all_goals apply Fp.toZMod.injective
  all_goals simp only [map_mul, Fp.toZMod_inv, ← div_eq_mul_inv]
  · change v (reference p q).x / v (reference p q).z = v (reference p p).x / v (reference p p).z
    rw [vx, vz]; field_simp
  · change v (reference p q).y / v (reference p q).z = v (reference p p).y / v (reference p p).z
    rw [vy, vz]; field_simp
end Crypto.P256.PointAdd
