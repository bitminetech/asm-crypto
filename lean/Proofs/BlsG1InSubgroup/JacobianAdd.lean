import Proofs.BlsG1InSubgroup.Jacobian

namespace Crypto.BlsG1InSubgroup

open Crypto.BlsG1Add (project selected_formula add_on_curve)
open Crypto.BlsG1Double (onCurve double_on_curve)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp
open WeierstrassCurve.Jacobian
open scoped WeierstrassCurve.Jacobian

private theorem polynomial_scale (p q : G1 Fp)
    (hp : curve.Equation (raw p)) (hq : curve.Equation (raw q)) :
    raw (BlsG1Add.polynomial p q) = (-(2 * (p.z * q.z))) • curve.addXYZ (raw p) (raw q) := by
  have x := WeierstrassCurve.Jacobian.addX_eq' hp hq
  simp [curve,raw,WeierstrassCurve.Jacobian.addZ] at x
  have y := WeierstrassCurve.Jacobian.negAddY_eq' (W' := curve) (raw p) (raw q)
  simp [curve,raw,WeierstrassCurve.Jacobian.addZ] at y
  funext axis
  fin_cases axis
  · simp [raw,smul_fin3,addXYZ,curve,BlsG1Add.polynomial,project]
    linear_combination -4 * x
  · simp [raw,smul_fin3,addXYZ,addY,negY,curve,BlsG1Add.polynomial,project]
    linear_combination -8 * y - (8 * (p.y * q.z ^ 3 - q.y * p.z ^ 3)) * x
  · simp [raw,smul_fin3,addXYZ,BlsG1Add.polynomial,project,WeierstrassCurve.Jacobian.addZ]
    ring

theorem groupPoint_congr {p q : G1 Fp} (pv : onCurve p) (qv : onCurve q) (same : p = q) :
    groupPoint p pv = groupPoint q qv := by
  subst q
  rfl

theorem groupPoint_add (p q : G1 Fp) (pv : onCurve p) (qv : onCurve q) :
    groupPoint (p.add q) (add_on_curve p q pv qv) = groupPoint p pv + groupPoint q qv := by
  by_cases pz : p.z = 0
  · have zero : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr pz
    have same : p.add q = q := by rw [selected_formula,if_pos zero]
    simp [same,groupPoint_infinity pv pz]
  have pFinite : FieldOps.isZero p.z = false := isInfinity_false pz
  by_cases qz : q.z = 0
  · have zero : FieldOps.isZero q.z = true := Fp.isZero_iff.mpr qz
    have same : p.add q = p := by
      simp only [selected_formula,pFinite,zero,Bool.false_eq_true,if_false,if_true]
    simp [same,groupPoint_infinity qv qz]
  have hn := finite_nonsingular p pv pz
  have kn := finite_nonsingular q qv qz
  let a := project p q
  have native := selected_formula p q
  have qFinite : FieldOps.isZero q.z = false := isInfinity_false qz
  rw [pFinite,qFinite] at native
  simp only [Bool.false_eq_true,if_false] at native
  change p.add q = (if FieldOps.beq a.u1 a.u2 then
      if FieldOps.beq a.s1 a.s2 then p.double else G1.zero else BlsG1Add.polynomial p q) at native
  have nativeX : a.u1 = a.u2 ↔
      raw p 0 * (raw q 2)^2 = raw q 0 * (raw p 2)^2 := by
    simp [a,project,raw,pow_succ]
  have nativeY : a.s1 = a.s2 ↔
      raw p 1 * (raw q 2)^3 = raw q 1 * (raw p 2)^3 := by
    simp [a,project,raw,pow_succ,mul_assoc]
  have addClass : (groupPoint p pv + groupPoint q qv).point = ⟦curve.add (raw p) (raw q)⟧ := by
    rw [Point.add_point,groupPoint_finite pv pz,groupPoint_finite qv qz,addMap_eq]
  by_cases x : a.u1 = a.u2
  · have xb : FieldOps.beq a.u1 a.u2 = true := Fp.beq_iff.mpr x
    by_cases y : a.s1 = a.s2
    · have yb : FieldOps.beq a.s1 a.s2 = true := Fp.beq_iff.mpr y
      rw [if_pos xb,if_pos yb] at native
      have same := equiv_of_X_eq_of_Y_eq pz qz (nativeX.mp x) (nativeY.mp y)
      have qeq : groupPoint q qv = groupPoint p pv := by
        apply Point.ext
        rw [groupPoint_finite pv pz,groupPoint_finite qv qz]
        exact (Quotient.sound same).symm
      rw [groupPoint_congr _ (double_on_curve p pv) native,qeq]
      exact groupPoint_double p pv
    · have yb : FieldOps.beq a.s1 a.s2 = false := by
        cases seen : FieldOps.beq a.s1 a.s2
        · rfl
        · exact False.elim (y (Fp.beq_iff.mp seen))
      rw [if_pos xb,yb] at native
      simp only [Bool.false_eq_true,if_false] at native
      have apart := not_equiv_of_Y_ne ((not_congr nativeY).mp y)
      have rawZero : curve.add (raw p) (raw q) 2 = 0 := by
        rw [add_of_not_equiv apart,addXYZ_Z,addZ_of_X_eq (nativeX.mp x)]
      have computed := equiv_zero_of_Z_eq_zero (nonsingular_add hn kn) rawZero
      apply Point.ext
      have atInfinity : (p.add q).z = 0 := (congrArg (fun p : G1 Fp => p.z) native).trans rfl
      rw [groupPoint_infinity _ atInfinity,Point.zero_point,addClass]
      exact (Quotient.sound computed).symm
  · have xb : FieldOps.beq a.u1 a.u2 = false := by
      cases seen : FieldOps.beq a.u1 a.u2
      · rfl
      · exact False.elim (x (Fp.beq_iff.mp seen))
    rw [xb] at native
    simp only [Bool.false_eq_true,if_false] at native
    have apart := not_equiv_of_X_ne ((not_congr nativeX).mp x)
    let scale : Fp := -(2 * (p.z * q.z))
    have unit : IsUnit scale := (neg_ne_zero.mpr (mul_ne_zero (by decide +kernel) (mul_ne_zero pz qz))).isUnit
    have form : raw (p.add q) = scale • curve.add (raw p) (raw q) := by
      rw [native,add_of_not_equiv apart]
      exact polynomial_scale p q hn.1 kn.1
    have n : curve.Nonsingular (raw (p.add q)) := by
      rw [form,nonsingular_smul _ unit]
      exact nonsingular_add hn kn
    apply Point.ext
    rw [groupPoint_raw _ _ n,form,smul_eq _ unit,addClass]

end Crypto.BlsG1InSubgroup
