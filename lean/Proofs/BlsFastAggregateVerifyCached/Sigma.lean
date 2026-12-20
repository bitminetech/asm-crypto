import Proofs.BlsG1InSubgroup.FixedScalar

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsG1InSubgroup
open Crypto.BlsG1Double (onCurve)
open Crypto.BlsG1Add (add_on_curve project polynomial selected_formula)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

local notation "β₁" => (G1.beta : Fp)
variable {p q : G1 Fp}

theorem beta_cube : β₁ ^ 3 = 1 := by decide +kernel

theorem beta_nz : β₁ ≠ 0 := by
  intro h
  have t := beta_cube
  rw [h,zero_pow (by decide : 3 ≠ 0)] at t
  exact zero_ne_one t


def twist (b : Fp) (p : G1 Fp) : G1 Fp := ⟨b * p.x,p.y,p.z⟩

variable {b : Fp}
theorem twist_curve (cube : b ^ 3 = 1) (hp : onCurve p) : onCurve (twist b p) := by
  cases p
  simp only [onCurve,twist,mul_pow,cube,one_mul]
  exact hp

private theorem field_eq (x y : Fp) : FieldOps.beq x y = true ↔ x = y := Fp.beq_iff

theorem twist_equal (nz : b ≠ 0) (p q : G1 Fp) :
    (twist b p).projectiveEq (twist b q) = p.projectiveEq q := by
  cases p
  cases q
  apply Bool.eq_iff_iff.mpr
  simp only [G1.projectiveEq,twist]
  split
  · rfl
  split
  · rfl
  simp only [Bool.and_eq_true,field_eq,mul_assoc b,mul_right_inj' nz]

private theorem self_equal (p : G1 Fp) : p.projectiveEq p = true := by
  unfold G1.projectiveEq
  split
  · assumption
  · rw [Bool.and_eq_true,field_eq,field_eq]
    exact ⟨rfl,rfl⟩

theorem twist_double (cube : b ^ 3 = 1) (p : G1 Fp) :
    twist b p.double = (twist b p).double := by
  cases p
  simp only [G1.double,twist]
  split
  · rfl
  · simp only [G1.mk.injEq]
    have b4 : b ^ 4 = b := by rw [pow_succ,cube,one_mul]
    have b6 : b ^ 6 = 1 := by calc
      _ = (b^3)^2 := by ring
      _ = 1 := by rw [cube,one_pow]
    refine ⟨?_,?_,trivial⟩ <;> ring_nf <;> simp only [b4,b6,cube]
    ring

theorem twist_polynomial (cube : b ^ 3 = 1) (p q : G1 Fp) :
    polynomial (twist b p) (twist b q) =
      ⟨(polynomial p q).x,(polynomial p q).y,b * (polynomial p q).z⟩ := by
  cases p
  cases q
  simp only [polynomial,project,twist,G1.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> simp only [cube] <;> ring

private theorem scaled (cube : b ^ 3 = 1) (nz : b ≠ 0) (p : G1 Fp) :
    G1.projectiveEq (twist b p) ⟨p.x,p.y,b * p.z⟩ = true := by
  cases p
  have zero (x : Fp) : FieldOps.isZero x = true ↔ x = 0 := Fp.isZero_iff
  simp only [G1.projectiveEq,twist,zero,mul_eq_zero,nz,false_or]
  split
  · rw [zero,mul_eq_zero]
    exact Or.inr (by assumption)
  · rw [Bool.and_eq_true,field_eq,field_eq]
    constructor <;> ring_nf <;> simp only [cube,one_mul,mul_one]

private theorem same_z (b : Fp) (p : G1 Fp) : (twist b p).z = p.z := by cases p; rfl

private theorem same_y (b : Fp) (p : G1 Fp) : (twist b p).y = p.y := by cases p; rfl

private theorem compare_s (p q : G1 Fp) :
    FieldOps.beq (project p q).s1 (project p q).s2 =
    FieldOps.beq (p.y * q.z * (q.z * q.z)) (q.y * p.z * (p.z * p.z)) := rfl

private theorem same_s (b : Fp) (p q : G1 Fp) :
    FieldOps.beq (project (twist b p) (twist b q)).s1 (project (twist b p) (twist b q)).s2 =
    FieldOps.beq (project p q).s1 (project p q).s2 := by
  rw [compare_s,compare_s,same_y,same_y,same_z,same_z]

private theorem same_u (nz : b ≠ 0) (p q : G1 Fp) :
    FieldOps.beq (project (twist b p) (twist b q)).u1 (project (twist b p) (twist b q)).u2 =
    FieldOps.beq (project p q).u1 (project p q).u2 := by
  cases p
  cases q
  apply Bool.eq_iff_iff.mpr
  simp only [field_eq,project,twist,mul_assoc b,mul_right_inj' nz]

private theorem twist_zero (b : Fp) : (twist b G1.zero).projectiveEq G1.zero = true := by
  rw [G1.projectiveEq,same_z]
  rfl

theorem twist_add_compare (cube : b ^ 3 = 1) (nz : b ≠ 0) (p q : G1 Fp) :
    (twist b (p.add q)).projectiveEq ((twist b p).add (twist b q)) = true := by
  rw [selected_formula,selected_formula,same_u nz,same_s,same_z,same_z]
  split
  · exact self_equal _
  split
  · exact self_equal _
  split
  · split
    · rw [twist_double cube]
      exact self_equal _
    · exact twist_zero _
  rw [twist_polynomial cube]
  exact scaled cube nz _

theorem sigma_curve (hp : onCurve p) : onCurve p.sigma := twist_curve beta_cube hp

theorem sigma_equal (p q : G1 Fp) :
    p.sigma.projectiveEq q.sigma = p.projectiveEq q := twist_equal beta_nz p q

theorem sigma_add_compare (p q : G1 Fp) :
    (p.add q).sigma.projectiveEq (p.sigma.add q.sigma) = true :=
  twist_add_compare beta_cube beta_nz p q

#print axioms beta_cube
#print axioms beta_nz
#print axioms twist_curve
#print axioms twist_equal
#print axioms twist_double
#print axioms twist_polynomial
#print axioms twist_add_compare
#print axioms sigma_curve
#print axioms sigma_equal
#print axioms sigma_add_compare

end Crypto.BlsFastAggregateVerifyCached
