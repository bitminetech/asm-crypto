import Proofs.BlsG1Add.Curve
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point

namespace Crypto.BlsG1InSubgroup

open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp
open WeierstrassCurve.Jacobian

/-- The short Weierstrass curve used by BLS12-381 G1. -/
def curve : WeierstrassCurve.Jacobian Fp := ⟨0,0,0,0,4⟩

def raw (p : G1 Fp) : Fin 3 → Fp := ![p.x,p.y,p.z]

private theorem finite_equation (p : G1 Fp) (valid : onCurve p) (finite : p.z ≠ 0) :
    curve.Equation (raw p) := by
  rw [equation_iff]
  have h := valid.resolve_left finite
  simpa [curve,raw,sub_eq_zero] using h

theorem finite_nonsingular (p : G1 Fp) (valid : onCurve p) (finite : p.z ≠ 0) :
    curve.Nonsingular (raw p) := by
  rw [nonsingular_iff]
  refine ⟨finite_equation p valid finite,.inr (.inr ?_)⟩
  simpa [curve,raw] using
    (mul_ne_zero (mul_ne_zero (by decide +kernel : (6 : Fp) ≠ 0) (by decide +kernel : (4 : Fp) ≠ 0))
      (pow_ne_zero 5 finite))

/-- Treat every concrete triple with zero Z as the single point at infinity. -/
noncomputable def groupPoint (p : G1 Fp) (valid : onCurve p) : curve.Point :=
  if finite : p.z ≠ 0 then Point.mk ((nonsingularLift_iff (raw p)).mpr (finite_nonsingular p valid finite))
  else 0

theorem groupPoint_infinity {p : G1 Fp} (valid : onCurve p) (atInfinity : p.z = 0) :
    groupPoint p valid = 0 := by
  simp [groupPoint,atInfinity]

theorem groupPoint_finite {p : G1 Fp} (valid : onCurve p) (finite : p.z ≠ 0) :
    (groupPoint p valid).point = ⟦raw p⟧ := by
  simp [groupPoint,finite]

theorem groupPoint_raw (p : G1 Fp) (valid : onCurve p)
    (nonsingular : curve.Nonsingular (raw p)) : (groupPoint p valid).point = ⟦raw p⟧ := by
  by_cases zero : p.z = 0
  · rw [groupPoint_infinity valid zero,Point.zero_point]
    exact (Quotient.sound (equiv_zero_of_Z_eq_zero nonsingular zero)).symm
  · exact groupPoint_finite valid zero

private theorem double_formula (p : G1 Fp) (finite : p.z ≠ 0) :
    raw p.double = curve.dblXYZ (raw p) := by
  have zero : FieldOps.isZero p.z = false := by
    cases h : FieldOps.isZero p.z
    · rfl
    · exact False.elim (finite (Fp.isZero_iff.mp h))
  have notInfinity : FieldOps.isZero p.z ≠ true := fun h => finite (Fp.isZero_iff.mp h)
  rw [Crypto.BlsG1Double.formula,if_neg notInfinity]
  funext axis
  fin_cases axis <;>
    simp [raw,curve,Crypto.BlsG1Double.arithmetic,dblXYZ,dblX,dblY,dblZ,dblU_eq,negDblY,negY] <;> ring

theorem groupPoint_double (p : G1 Fp) (valid : onCurve p) :
    groupPoint p.double (Crypto.BlsG1Double.double_on_curve p valid) =
      groupPoint p valid + groupPoint p valid := by
  by_cases zero : p.z = 0
  · have infinite : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr zero
    have unchanged : p.double = p := by rw [Crypto.BlsG1Double.formula,if_pos infinite]
    simp [unchanged,groupPoint_infinity valid zero]
  · apply Point.ext
    rw [Point.add_point,groupPoint_finite valid zero,addMap_eq,add_self]
    have nonsingular : curve.Nonsingular (raw p.double) := by
      rw [double_formula p zero,← add_self]
      exact nonsingular_add (finite_nonsingular p valid zero) (finite_nonsingular p valid zero)
    rw [groupPoint_raw p.double _ nonsingular,double_formula p zero]

theorem isInfinity_false {p : G1 Fp} (finite : p.z ≠ 0) : p.isInfinity = false := by
  cases h : p.isInfinity
  · rfl
  · exact False.elim (finite (Fp.isZero_iff.mp h))

theorem groupPoint_ne_zero {p : G1 Fp} (valid : onCurve p) (finite : p.z ≠ 0) :
    groupPoint p valid ≠ 0 := by
  intro h
  have same := congrArg Point.point h
  rw [groupPoint_finite valid finite,Point.zero_point] at same
  exact not_equiv_of_Z_eq_zero_right finite rfl (Quotient.exact same)

theorem comparison_classes {p q : G1 Fp} (pv : onCurve p) (qv : onCurve q) :
    G1.projectiveEq p q = true ↔ groupPoint p pv = groupPoint q qv := by
  by_cases pz : p.z = 0 <;> by_cases qz : q.z = 0
  · have a : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr pz
    have b : FieldOps.isZero q.z = true := Fp.isZero_iff.mpr qz
    simp [G1.projectiveEq,a,b,groupPoint_infinity pv pz,groupPoint_infinity qv qz]
  · have a : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr pz
    have b : FieldOps.isZero q.z = false := isInfinity_false qz
    simp [G1.projectiveEq,a,b,groupPoint_infinity pv pz,eq_comm,
      groupPoint_ne_zero qv qz]
  · have a : FieldOps.isZero p.z = false := isInfinity_false pz
    have b : FieldOps.isZero q.z = true := Fp.isZero_iff.mpr qz
    simp [G1.projectiveEq,a,b,groupPoint_infinity qv qz,groupPoint_ne_zero pv pz]
  · have a : FieldOps.isZero p.z = false := isInfinity_false pz
    have b : FieldOps.isZero q.z = false := isInfinity_false qz
    rw [G1.projectiveEq,a,b]
    simp only [Bool.false_eq_true,if_false,Bool.and_eq_true]
    change (Fp.beq (p.x * (q.z * q.z)) (q.x * (p.z * p.z)) = true ∧
      Fp.beq (p.y * (q.z * q.z * q.z)) (q.y * (p.z * p.z * p.z)) = true) ↔ _
    rw [Fp.beq_iff,Fp.beq_iff]
    constructor
    · rintro ⟨x,y⟩
      apply Point.ext
      rw [groupPoint_finite pv pz,groupPoint_finite qv qz]
      apply Quotient.sound
      exact equiv_of_X_eq_of_Y_eq pz qz (by simpa [raw,pow_succ] using x)
        (by simpa [raw,pow_succ] using y)
    · intro same
      have lifted := congrArg Point.point same
      rw [groupPoint_finite pv pz,groupPoint_finite qv qz] at lifted
      have equivalent := Quotient.exact lifted
      exact ⟨by simpa [raw,pow_succ] using X_eq_of_equiv equivalent,
        by simpa [raw,pow_succ] using Y_eq_of_equiv equivalent⟩

end Crypto.BlsG1InSubgroup
