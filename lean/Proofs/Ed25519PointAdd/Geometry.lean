import Proofs.Ed25519PointDouble.Geometry

namespace Crypto.Ed25519.PointAdd

open PointDouble (F Extended OnCurve coefficient coefficientNat)
open Crypto.Ed25519.PointEncode (prime)
open EthLib.Cryptography.PowMod (natCast_pow_eq_one_iff)

def affineAdd (x y u v : F) : F × F :=
  (let k := coefficient * x * y * u * v; (x*v + y*u) / (1+k),
    let k := coefficient * x * y * u * v; (y*v + x*u) / (1-k))

private theorem nonsquare {n : Nat}
    (pow : Nat.powMod n ((prime - 1) / 2) prime ≠ 1 % prime)
    (ne : (n : F) ≠ 0) (x : F) : x ^ 2 ≠ (n : F) := by
  intro eq
  have nz : x ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide)] at eq
    exact ne eq.symm
  apply pow
  apply (natCast_pow_eq_one_iff prime n _).mp
  rw [← eq, ← pow_mul, show 2 * ((prime - 1) / 2) = prime - 1 by decide +kernel]
  exact ZMod.pow_card_sub_one_eq_one nz

private theorem coefficient_nonsquare (x : F) : x ^ 2 ≠ coefficient :=
  nonsquare (n := coefficientNat) (by decide +kernel)
    ((ZMod.natCast_eq_zero_iff _ _).not.mpr (by decide +kernel)) x

private theorem neg_coefficient_nonsquare (x : F) : x ^ 2 ≠ -coefficient := by
  rw [show -coefficient = ((prime - coefficientNat : Nat) : F) by
    rw [Nat.cast_sub (by decide +kernel), ZMod.natCast_self, zero_sub]
    rfl]
  exact nonsquare (n := prime - coefficientNat) (by decide +kernel)
    ((ZMod.natCast_eq_zero_iff _ _).not.mpr (by decide +kernel)) x

private theorem product_ne_one {x y u v : F} (p : OnCurve x y) (q : OnCurve u v) :
    (coefficient * x * y * u * v)^2 ≠ 1 := by
  intro h
  unfold OnCurve at p q
  let d := coefficient
  have factor : (d * (x*u)^2 + 1) * (d * (y*u)^2 - 1) = 0 := by
    dsimp [d]
    linear_combination
      (coefficient * u^2) * p -
      (coefficient^2 * x^2 * y^2 * u^2) * q +
      (1 - coefficient * u^2) * h
  rcases mul_eq_zero.mp factor with a | b
  · have prod : (-d) * (x*u)^2 = 1 := by linear_combination -a
    have nz : x*u ≠ 0 := by
      intro z
      simp [z] at prod
    apply neg_coefficient_nonsquare ((x*u)⁻¹)
    rw [inv_pow, ← one_div]
    exact ((eq_div_iff (pow_ne_zero 2 nz)).mpr prod).symm
  · have prod : d * (y*u)^2 = 1 := by linear_combination b
    have nz : y*u ≠ 0 := by
      intro z
      simp [z] at prod
    apply coefficient_nonsquare ((y*u)⁻¹)
    rw [inv_pow, ← one_div]
    exact ((eq_div_iff (pow_ne_zero 2 nz)).mpr prod).symm

theorem denominators {x y u v : F} (p : OnCurve x y) (q : OnCurve u v) :
    1 + coefficient * x * y * u * v ≠ 0 ∧ 1 - coefficient * x * y * u * v ≠ 0 := by
  have k := product_ne_one p q
  constructor <;> intro h <;> apply k
  · have e : coefficient * x * y * u * v = -1 := by linear_combination h
    rw [e]
    ring
  · have e : coefficient * x * y * u * v = 1 := by linear_combination -h
    rw [e]
    ring

theorem affineAdd_onCurve {x y u v : F} (p : OnCurve x y) (q : OnCurve u v) :
    OnCurve (affineAdd x y u v).1 (affineAdd x y u v).2 := by
  obtain ⟨gp, fm⟩ := denominators p q
  unfold OnCurve at *
  dsimp [affineAdd]
  let f := 1 - coefficient * x * y * u * v
  let g := 1 + coefficient * x * y * u * v
  change ((y*v + x*u)/f)^2 - ((x*v + y*u)/g)^2 =
    1 + coefficient * ((x*v + y*u)/g)^2 * ((y*v + x*u)/f)^2
  have hf : f ≠ 0 := fm
  have hg : g ≠ 0 := gp
  field_simp [hf, hg]
  let d := coefficient
  let Δp := y^2 - x^2
  let Δq := v^2 - u^2
  let uv := u^2 * v^2
  linear_combination
    ((d^2 * uv^2) * (Δp - 1 + d*x^2*y^2) - 2*d*uv^2 -
      d*uv*Δq*Δp - 2*d*uv + 2*uv*Δq + Δq^2 - 2*uv) * p +
    (d*uv*((Δp-1)^2 + 2*x^2*y^2) - 2*uv*(Δp-1) + Δq*(1-Δp) + 1) * q

namespace Extended

/-- RFC 8032 §5.1.4 in the exact projective representatives specified there. -/
def add (p q : Extended) : Extended :=
  let a := (p.y - p.x) * (q.y - q.x)
  let b := (p.y + p.x) * (q.y + q.x)
  let c := 2 * coefficient * p.t * q.t
  let d := 2 * p.z * q.z
  let e := b - a
  let f := d - c
  let g := d + c
  let h := b + a
  ⟨e*f, g*h, f*g, e*h⟩

theorem add_result (p q : Extended) (hp : p.WellFormed) (hq : q.WellFormed) :
    (add p q).WellFormed ∧ (add p q).affine =
      affineAdd p.affine.1 p.affine.2 q.affine.1 q.affine.2 := by
  obtain ⟨pz, pc, pt⟩ := hp
  obtain ⟨qz, qc, qt⟩ := hq
  let x := p.affine.1
  let y := p.affine.2
  let u := q.affine.1
  let v := q.affine.2
  have px : p.x = x*p.z := (div_mul_cancel₀ p.x pz).symm
  have py : p.y = y*p.z := (div_mul_cancel₀ p.y pz).symm
  have qu : q.x = u*q.z := (div_mul_cancel₀ q.x qz).symm
  have qv : q.y = v*q.z := (div_mul_cancel₀ q.y qz).symm
  have pxyt : p.t = x*y*p.z := by
    apply mul_left_cancel₀ pz
    rw [← pt, px, py]
    ring
  have quvt : q.t = u*v*q.z := by
    apply mul_left_cancel₀ qz
    rw [← qt, qu, qv]
    ring
  let a := x*v + y*u
  let h := y*v + x*u
  let f := 1 - coefficient*x*y*u*v
  let g := 1 + coefficient*x*y*u*v
  let scale := 2*p.z*q.z
  have scale_ne : scale ≠ 0 := mul_ne_zero (mul_ne_zero (by decide +kernel) pz) qz
  obtain ⟨gn, fn⟩ := denominators pc qc
  have shape : add p q = ⟨a*f*scale^2, g*h*scale^2, f*g*scale^2, a*h*scale^2⟩ := by
    unfold add
    dsimp only
    conv_lhs => rw [px, py, qu, qv, pxyt, quvt]
    congr 1 <;> dsimp [a, h, f, g, scale] <;> ring
  have aff : (add p q).affine = affineAdd x y u v := by
    rw [shape]
    unfold PointDouble.Extended.affine affineAdd
    dsimp only
    congr 1
    · change a*f*scale^2 / (f*g*scale^2) = a/g
      field_simp [show f ≠ 0 from fn, show g ≠ 0 from gn, scale_ne]
    · change g*h*scale^2 / (f*g*scale^2) = h/f
      field_simp [show f ≠ 0 from fn, show g ≠ 0 from gn, scale_ne]
  exact ⟨⟨by rw [shape]; exact mul_ne_zero (mul_ne_zero fn gn) (pow_ne_zero 2 scale_ne),
    by rw [aff]; exact affineAdd_onCurve pc qc,
    by rw [shape]; dsimp only; ring⟩, aff⟩

end Extended
end Crypto.Ed25519.PointAdd
