import Proofs.BlsG1Add.Arithmetic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG1Add

open Crypto.BlsG1Double (onCurve double_on_curve)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

private theorem chord {A : Type} [CommRing A] (u v s t c : A)
    (first : s^2 = u^3 + c) (second : t^2 = v^3 + c) :
    let h := v-u
    let d := t-s
    let x := d^2-(u+v)*h^2
    let y := d*(u*h^2-x)-s*h^3
    y^2 = x^3+c*h^6 := by
  let h := v-u
  let d := t-s
  let x := d^2-(u+v)*h^2
  let y := d*(u*h^2-x)-s*h^3
  have chord_difference : d^2+2*s*d-(v^3-u^3) = 0 := by
    dsimp only [d]
    linear_combination second - first
  have identity : y^2-(x^3+c*h^6) =
      h^6*(s^2-(u^3+c))-h^3*(u*h^2-x)*(d^2+2*s*d-(v^3-u^3)) := by
    dsimp only [y, x, h, d]
    ring
  rw [first, sub_self, mul_zero, chord_difference, mul_zero, sub_self] at identity
  exact sub_eq_zero.mp identity

theorem polynomial_on_curve (p q : G1 Fp)
    (first : p.y^2 = p.x^3 + 4*p.z^6) (second : q.y^2 = q.x^3 + 4*q.z^6) :
    (polynomial p q).y^2 = (polynomial p q).x^3 + 4*(polynomial p q).z^6 := by
  let a := project p q
  let h := a.u2-a.u1
  let d := a.s2-a.s1
  let x := d^2-(a.u1+a.u2)*h^2
  let y := d*(a.u1*h^2-x)-a.s1*h^3
  have pCurve : a.s1^2 = a.u1^3 + 4*(p.z*q.z)^6 := by
    dsimp only [a, project]
    linear_combination q.z^6 * first
  have qCurve : a.s2^2 = a.u2^3 + 4*(p.z*q.z)^6 := by
    dsimp only [a, project]
    linear_combination p.z^6 * second
  have xCoord : (polynomial p q).x = 4*x := by
    dsimp only [polynomial, x, h, d, a, project]
    ring
  have yCoord : (polynomial p q).y = 8*y := by
    dsimp only [polynomial, y, x, h, d, a, project]
    ring
  have zCoord : (polynomial p q).z = 2*p.z*q.z*h := by
    dsimp only [polynomial, h, a, project]
    ring
  have normalized : y^2 = x^3+(4*(p.z*q.z)^6)*h^6 :=
    chord a.u1 a.u2 a.s1 a.s2 (4*(p.z*q.z)^6) pCurve qCurve
  rw [xCoord, yCoord, zCoord]
  linear_combination 64 * normalized

theorem add_on_curve (p q : G1 Fp) (first : onCurve p) (second : onCurve q) :
    onCurve (G1.add p q) := by
  rw [selected_formula]
  split
  · exact second
  · rename_i pFinite
    split
    · exact first
    · rename_i qFinite
      split
      · split
        · exact double_on_curve p first
        · exact .inl rfl
      · exact .inr (polynomial_on_curve p q
          (first.resolve_left (fun z => pFinite (Fp.isZero_iff.mpr z)))
          (second.resolve_left (fun z => qFinite (Fp.isZero_iff.mpr z))))

end Crypto.BlsG1Add
