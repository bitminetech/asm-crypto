import Proofs.BlsG1InSubgroup.FixedScalar

namespace Crypto.BlsG1InSubgroup
open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1 blsX)
open scoped EthLib.Cryptography.Bls.Fp
open WeierstrassCurve.Jacobian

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

/-- Valid projective representatives with equal encoded points denote the same group point. -/
theorem projective_equal_group {p q : G1 Fp} (pv : onCurve p) (qv : onCurve q)
    (equal : G1.projectiveEq p q = true) : groupPoint p pv = groupPoint q qv := by
  by_cases pz : p.z = 0
  · have qz : q.z = 0 := by
      have e : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr pz
      have h := equal
      simp only [G1.projectiveEq,e,if_true] at h
      exact Fp.isZero_iff.mp h
    rw [groupPoint_infinity pv pz,groupPoint_infinity qv qz]
  · have qz : q.z ≠ 0 := by
      intro qz
      have e : FieldOps.isZero p.z = false := isInfinity_false pz
      have f : FieldOps.isZero q.z = true := Fp.isZero_iff.mpr qz
      simp [G1.projectiveEq,e,f] at equal
    have equiv := (projective_eq_finite p q pz qz).mp equal
    apply Point.ext
    rw [groupPoint_finite pv pz,groupPoint_finite qv qz]
    exact Quotient.sound equiv

/-- The comparison is independent of the representative used for its second point. -/
theorem comparison_right_group_congr (p : G1 Fp) {q r : G1 Fp}
    (qv : onCurve q) (rv : onCurve r) (same : groupPoint q qv = groupPoint r rv) :
    comparison p q = comparison p r := by
  rw [comparison_eq,comparison_eq]
  congr 1
  apply projective_right_congr _ (neg_on_curve qv) (neg_on_curve rv)
  rw [groupPoint_neg qv,groupPoint_neg rv,same]

theorem comparison_product_group (p q : G1 Fp) (qv : onCurve q)
    (pv : onCurve p)
    (same : groupPoint q qv = groupPoint ((p.mulNat blsX).mulNat blsX)
      (mulNat_on_curve _ (mulNat_on_curve p pv blsX) blsX)) :
    comparison p q = G1.inSubgroup p := by
  rw [comparison_right_group_congr p qv (mulNat_on_curve _ (mulNat_on_curve p pv blsX) blsX) same]
  exact compare_scalar_products p
/-- Two implementation-defined projective scalar results preserve the subgroup test. -/
theorem comparison_two_projective_products (p first second : G1 Fp)
    (pv : onCurve p) (fv : onCurve first) (sv : onCurve second)
    (firstEq : G1.projectiveEq first (p.mulNat blsX) = true)
    (secondEq : G1.projectiveEq second (first.mulNat blsX) = true) :
    comparison p second = G1.inSubgroup p := by
  apply comparison_product_group p second sv pv
  have firstGroup := projective_equal_group fv (mulNat_on_curve p pv blsX) firstEq
  have secondGroup := projective_equal_group sv (mulNat_on_curve first fv blsX) secondEq
  calc
    groupPoint second sv = groupPoint (first.mulNat blsX) (mulNat_on_curve first fv blsX) := secondGroup
    _ = lowFirst (groupPoint first fv) blsX := groupPoint_mulNat first fv blsX
    _ = lowFirst (groupPoint (p.mulNat blsX) (mulNat_on_curve p pv blsX)) blsX := by rw [firstGroup]
    _ = groupPoint ((p.mulNat blsX).mulNat blsX)
        (mulNat_on_curve _ (mulNat_on_curve p pv blsX) blsX) :=
      (groupPoint_mulNat (p.mulNat blsX) (mulNat_on_curve p pv blsX) blsX).symm
end Crypto.BlsG1InSubgroup
