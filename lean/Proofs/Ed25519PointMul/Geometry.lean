import Proofs.Ed25519PointAdd.Geometry
import Mathlib.Algebra.Group.Defs

namespace Crypto.Ed25519.PointMul

open PointDouble (F OnCurve affineDouble coefficient)
open PointAdd (affineAdd)

structure Affine where
  x : F
  y : F
  onCurve : OnCurve x y

@[ext] theorem Affine.ext {p q : Affine} (x : p.x = q.x) (y : p.y = q.y) : p = q := by
  cases p
  cases q
  cases x
  cases y
  rfl

def Affine.add (p q : Affine) : Affine :=
  ⟨(affineAdd p.x p.y q.x q.y).1, (affineAdd p.x p.y q.x q.y).2,
    PointAdd.affineAdd_onCurve p.onCurve q.onCurve⟩

def Affine.zero : Affine := ⟨0, 1, by simp [OnCurve]⟩

private theorem Affine.add_comm (p q : Affine) : p.add q = q.add p := by
  apply Affine.ext <;> change _ / _ = _ / _ <;> congr 1 <;> ring

private theorem Affine.zero_add (p : Affine) : zero.add p = p := by
  apply Affine.ext <;> simp [zero, add, affineAdd]

private theorem combineFractions (a b c e l m k : F) (hc : c ≠ 0) (he : e ≠ 0) :
    (a / c * l + b / e * m) / (1 + k * (a / c) * (b / e)) =
      (a * e * l + b * c * m) / (c * e + k * a * b) := by
  calc
    _ = ((a * e * l + b * c * m) / (c * e)) /
          ((c * e + k * a * b) / (c * e)) := by
        congr 1 <;> field_simp
    _ = _ := div_div_div_cancel_right₀ (mul_ne_zero hc he) _ _

private theorem combineDenom (a b c e k : F) (hc : c ≠ 0) (he : e ≠ 0)
    (h : 1 + k * (a / c) * (b / e) ≠ 0) :
    c * e + k * a * b ≠ 0 := by
  have eq : 1 + k * (a / c) * (b / e) = (c * e + k * a * b) / (c * e) := by
    field_simp
  rw [eq] at h
  exact (div_ne_zero_iff.mp h).1

-- Multiplying each coordinate by a common denominator gives polynomial
-- identities modulo the three curve equations.
set_option maxHeartbeats 2000000 in
private theorem assocCross (x y u v r s : F)
    (hp : OnCurve x y) (hq : OnCurve u v) (hr : OnCurve r s) :
    let a := x*v + y*u
    let b := y*v + x*u
    let c := 1+coefficient*x*y*u*v
    let e := 1-coefficient*x*y*u*v
    let a' := u*s + v*r
    let b' := v*s + u*r
    let c' := 1+coefficient*u*v*r*s
    let e' := 1-coefficient*u*v*r*s
    (a*e*s + b*c*r) * (c'*e' + coefficient*x*y*a'*b') =
      (x*b'*c' + y*a'*e') * (c*e + coefficient*r*s*a*b) ∧
    (b*c*s + a*e*r) * (c'*e' - coefficient*x*y*a'*b') =
      (y*b'*c' + x*a'*e') * (c*e - coefficient*r*s*a*b) := by
  dsimp only
  unfold OnCurve at hp hq hr
  constructor <;> grind (ringSteps := 100000)

private theorem Affine.add_assoc (p q r : Affine) : (p.add q).add r = p.add (q.add r) := by
  let d := coefficient
  let a := p.x*q.y + p.y*q.x
  let b := p.y*q.y + p.x*q.x
  let c := 1+d*p.x*p.y*q.x*q.y
  let e := 1-d*p.x*p.y*q.x*q.y
  let a' := q.x*r.y + q.y*r.x
  let b' := q.y*r.y + q.x*r.x
  let c' := 1+d*q.x*q.y*r.x*r.y
  let e' := 1-d*q.x*q.y*r.x*r.y
  have ⟨hc, he⟩ : c ≠ 0 ∧ e ≠ 0 := PointAdd.denominators p.onCurve q.onCurve
  have ⟨hc', he'⟩ : c' ≠ 0 ∧ e' ≠ 0 := PointAdd.denominators q.onCurve r.onCurve
  have ⟨hl, hl'⟩ := PointAdd.denominators (p.add q).onCurve r.onCurve
  have ⟨hr, hr'⟩ := PointAdd.denominators p.onCurve (q.add r).onCurve
  change 1 + d * (a/c) * (b/e) * r.x * r.y ≠ 0 at hl
  change 1 - d * (a/c) * (b/e) * r.x * r.y ≠ 0 at hl'
  change 1 + d * p.x * p.y * (a'/c') * (b'/e') ≠ 0 at hr
  change 1 - d * p.x * p.y * (a'/c') * (b'/e') ≠ 0 at hr'
  have hlx := combineDenom a b c e (d*r.x*r.y) hc he
  have hlx : c*e + (d*r.x*r.y)*a*b ≠ 0 := hlx (by convert hl using 1; ring)
  have hly := combineDenom b a e c (-d*r.x*r.y) he hc
  have hly : e*c + (-d*r.x*r.y)*b*a ≠ 0 := hly (by convert hl' using 1; ring)
  have hrx := combineDenom b' a' e' c' (d*p.x*p.y) he' hc'
  have hrx : e'*c' + (d*p.x*p.y)*b'*a' ≠ 0 := hrx (by convert hr using 1; ring)
  have hry := combineDenom b' a' e' c' (-d*p.x*p.y) he' hc'
  have hry : e'*c' + (-d*p.x*p.y)*b'*a' ≠ 0 := hry (by convert hr' using 1; ring)
  have ⟨hx, hy⟩ := assocCross p.x p.y q.x q.y r.x r.y p.onCurve q.onCurve r.onCurve
  change (a*e*r.y + b*c*r.x) * (c'*e' + d*p.x*p.y*a'*b') =
    (p.x*b'*c' + p.y*a'*e') * (c*e + d*r.x*r.y*a*b) at hx
  change (b*c*r.y + a*e*r.x) * (c'*e' - d*p.x*p.y*a'*b') =
    (p.y*b'*c' + p.x*a'*e') * (c*e - d*r.x*r.y*a*b) at hy
  apply Affine.ext
  · change ((a/c) * r.y + (b/e) * r.x) / (1 + d * (a/c) * (b/e) * r.x * r.y) =
      (p.x * (b'/e') + p.y * (a'/c')) / (1 + d * p.x * p.y * (a'/c') * (b'/e'))
    calc
      _ = (a*e*r.y + b*c*r.x) / (c*e + (d*r.x*r.y)*a*b) := by
        convert combineFractions a b c e r.y r.x (d*r.x*r.y) hc he using 2; ring
      _ = (b'*c'*p.x + a'*e'*p.y) / (e'*c' + (d*p.x*p.y)*b'*a') :=
        (div_eq_div_iff hlx hrx).mpr (by linear_combination hx)
      _ = _ := by
        symm
        convert combineFractions b' a' e' c' p.x p.y (d*p.x*p.y) he' hc' using 2 <;> ring
  · change ((b/e) * r.y + (a/c) * r.x) / (1 - d * (a/c) * (b/e) * r.x * r.y) =
      (p.y * (b'/e') + p.x * (a'/c')) / (1 - d * p.x * p.y * (a'/c') * (b'/e'))
    calc
      _ = (b*c*r.y + a*e*r.x) / (e*c + (-d*r.x*r.y)*b*a) := by
        convert combineFractions b a e c r.y r.x (-d*r.x*r.y) he hc using 2; ring
      _ = (b'*c'*p.y + a'*e'*p.x) / (e'*c' + (-d*p.x*p.y)*b'*a') :=
        (div_eq_div_iff hly hry).mpr (by linear_combination hy)
      _ = _ := by
        symm
        convert combineFractions b' a' e' c' p.y p.x (-d*p.x*p.y) he' hc' using 2 <;> ring

instance : Add Affine := ⟨Affine.add⟩
instance : Zero Affine := ⟨Affine.zero⟩

instance : AddCommMonoid Affine where
  add_assoc := Affine.add_assoc
  zero_add := Affine.zero_add
  add_zero p := (Affine.add_comm p Affine.zero).trans (Affine.zero_add p)
  add_comm := Affine.add_comm
  nsmul := nsmulRec

instance : Neg Affine := ⟨fun p => ⟨-p.x, p.y, by
  have curve := p.onCurve
  simpa [OnCurve, neg_sq] using curve⟩⟩

instance : AddCommGroup Affine where
  neg_add_cancel p := by
    have nonzero := (PointAdd.denominators (-p).onCurve p.onCurve).2
    apply Affine.ext
    · change (-p.x * p.y + p.y * p.x) / _ = 0
      rw [show -p.x * p.y + p.y * p.x = 0 by ring, zero_div]
    · change (p.y * p.y + -p.x * p.x) /
        (1 - coefficient * -p.x * p.y * p.x * p.y) = 1
      apply (div_eq_iff nonzero).mpr
      change p.y * p.y + -p.x * p.x = 1 * (1 - coefficient * -p.x * p.y * p.x * p.y)
      have curve := p.onCurve
      unfold OnCurve at curve
      linear_combination curve
  zsmul := zsmulRec

def Affine.normalize {p : PointDouble.Extended} (valid : p.WellFormed) : Affine :=
  ⟨p.affine.1, p.affine.2, valid.2.1⟩

theorem affineDouble_eq_add (p : Affine) :
    affineDouble p.x p.y = ((p + p).x, (p + p).y) := by
  change affineDouble p.x p.y = affineAdd p.x p.y p.x p.y
  apply Prod.ext <;> change _ / _ = _ / _ <;> congr 1 <;> ring

end Crypto.Ed25519.PointMul
