import Proofs.BlsG1InSubgroup.ScalarBridge

namespace Crypto.BlsG1InSubgroup

open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1 blsX)
open scoped EthLib.Cryptography.Bls.Fp
open WeierstrassCurve.Jacobian

theorem neg_on_curve {p : G1 Fp} (valid : onCurve p) : onCurve p.neg := by
  rcases valid with inf|finite
  · exact .inl inf
  · right
    change (-p.y)^2 = p.x^3 + 4 * p.z^6
    rw [neg_sq]
    exact finite

theorem groupPoint_neg {p : G1 Fp} (valid : onCurve p) :
    groupPoint p.neg (neg_on_curve valid) = -groupPoint p valid := by
  by_cases infinity : p.z = 0
  · have negInfinity : p.neg.z = 0 := infinity
    rw [groupPoint_infinity valid infinity,groupPoint_infinity _ negInfinity,neg_zero]
  · have negFinite : p.neg.z ≠ 0 := infinity
    apply Point.ext
    rw [Point.neg_point,groupPoint_finite valid infinity,groupPoint_finite _ negFinite,negMap_eq]
    have exactCoordinates : raw p.neg = curve.neg (raw p) := by
      funext i
      fin_cases i <;> simp [raw,curve,G1.neg,WeierstrassCurve.Jacobian.neg,negY]
    rw [exactCoordinates]

private theorem highSquare_group (p : G1 Fp) (valid : onCurve p) :
    groupPoint (multiplyHigh (multiplyHigh p blsX) blsX)
      (multiplyHigh_on_curve _ (multiplyHigh_on_curve p valid blsX) blsX) =
    groupPoint ((p.mulNat blsX).mulNat blsX)
      (mulNat_on_curve _ (mulNat_on_curve p valid blsX) blsX) := by
  have step := scalar_bridge p valid blsX
  rw [groupPoint_multiplyHigh _ (multiplyHigh_on_curve p valid blsX) blsX,
    groupPoint_mulNat _ (mulNat_on_curve p valid blsX) blsX, step,scalar_order]

private theorem projective_eq_finite (p q : G1 Fp) (pz : p.z ≠ 0) (qz : q.z ≠ 0) :
    G1.projectiveEq p q = true ↔ raw p ≈ raw q := by
  have a : FieldOps.isZero p.z = false := isInfinity_false pz
  have b : FieldOps.isZero q.z = false := isInfinity_false qz
  rw [G1.projectiveEq,a,b]
  simp only [Bool.false_eq_true,if_false,Bool.and_eq_true]
  change (Fp.beq (p.x * (q.z * q.z)) (q.x * (p.z * p.z)) = true ∧
    Fp.beq (p.y * (q.z * q.z * q.z)) (q.y * (p.z * p.z * p.z)) = true) ↔ _
  rw [Fp.beq_iff,Fp.beq_iff]
  constructor
  · rintro ⟨x,y⟩
    exact equiv_of_X_eq_of_Y_eq pz qz (by simpa [raw,pow_succ] using x)
      (by simpa [raw,pow_succ] using y)
  · intro h
    exact ⟨by simpa [raw,pow_succ] using X_eq_of_equiv h,
      by simpa [raw,pow_succ] using Y_eq_of_equiv h⟩

private theorem projective_right_congr (p : G1 Fp) {q r : G1 Fp} (qv : onCurve q) (rv : onCurve r)
    (same : groupPoint q qv = groupPoint r rv) : G1.projectiveEq p q = G1.projectiveEq p r := by
  by_cases qz : q.z = 0
  · have rz : r.z = 0 := by
      by_contra nonzero
      exact groupPoint_ne_zero rv nonzero (same.symm.trans (groupPoint_infinity qv qz))
    have e : FieldOps.isZero q.z = true := Fp.isZero_iff.mpr qz
    have f : FieldOps.isZero r.z = true := Fp.isZero_iff.mpr rz
    simp [G1.projectiveEq,e,f]
  · have rz : r.z ≠ 0 := fun zero => groupPoint_ne_zero qv qz (same.trans (groupPoint_infinity rv zero))
    by_cases pz : p.z = 0
    · have a : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr pz
      have b : FieldOps.isZero q.z = false := isInfinity_false qz
      have c : FieldOps.isZero r.z = false := isInfinity_false rz
      simp [G1.projectiveEq,a,b,c]
    · apply Bool.eq_iff_iff.mpr
      rw [projective_eq_finite p q pz qz,projective_eq_finite p r pz rz]
      have eq := congrArg Point.point same
      rw [groupPoint_finite qv qz,groupPoint_finite rv rz] at eq
      have qr := Quotient.exact eq
      exact ⟨fun pq => Setoid.trans pq qr, fun pr => Setoid.trans pr (Setoid.symm qr)⟩

theorem fixed_scalar (p : G1 Fp) (valid : onCurve p) :
    comparison p (multiplyHigh (multiplyHigh p blsX) blsX) = G1.inSubgroup p := by
  rw [comparison_eq, G1.inSubgroup]
  cases mode : p.isInfinity
  · simp only [Bool.false_or,Bool.false_eq_true,if_false]
    have high := multiplyHigh_on_curve _ (multiplyHigh_on_curve p valid blsX) blsX
    have low := mulNat_on_curve _ (mulNat_on_curve p valid blsX) blsX
    apply projective_right_congr _ (neg_on_curve high) (neg_on_curve low)
    rw [groupPoint_neg high,groupPoint_neg low,highSquare_group p valid]
  · simp only [Bool.true_or,if_true]

#print axioms fixed_scalar

end Crypto.BlsG1InSubgroup
