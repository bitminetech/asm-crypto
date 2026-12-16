import Proofs.BlsG2Mul.GroupBridge
import Proofs.BlsG2Double.Curve

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

namespace Crypto.BlsG2Mul
open EthLib.Cryptography.Bls (G1 G2 Fp Fp2)
open EthLib.Cryptography (FieldOps)

theorem twist_eq : twist = G2.bTwist := by
  apply Fp2.ext <;> apply Fp.ext <;> decide +kernel

theorem three_ne : (3 : Fp2) ≠ 0 := by
  rw [Fp2.numeral_eq]
  intro h
  have bad := congrArg (fun v : Fp2 => v.c0.val) h
  change (Fp.ofNat 3).val = (0 : Fp).val at bad
  rw [Fp.val_ofNat,Fp.val_zero] at bad
  exact (by decide +kernel : 3 % Fp.modulus ≠ 0) bad

theorem twist_ne : twist ≠ 0 := by
  rw [twist_eq]
  intro h
  have bad := congrArg (fun v : Fp2 => v.c0.val) h
  change (Fp.ofNat 4).val = (0 : Fp).val at bad
  rw [Fp.val_ofNat,Fp.val_zero] at bad
  exact (by decide +kernel : 4 % Fp.modulus ≠ 0) bad

theorem valid_of_finite_onCurve (p : G2) (hz : p.z ≠ 0)
    (he : p.y ^ 2 = p.x ^ 3 + G2.bTwist * p.z ^ 6) : Valid p := by
  rw [← twist_eq] at he
  have hd : 3 * p.x ^ 2 ≠ 0 ∨ 2 * p.y ≠ 0 := by
    by_cases hy : p.y = 0
    · left
      have hx : p.x ≠ 0 := by
        intro hx
        rw [hx,hy,zero_pow (by decide),zero_pow (by decide),zero_add] at he
        exact (mul_ne_zero twist_ne (pow_ne_zero _ hz)) he.symm
      exact mul_ne_zero three_ne (pow_ne_zero _ hx)
    · exact .inr (mul_ne_zero two_ne hy)
  unfold Valid G1.Law.Valid
  apply (WeierstrassCurve.Jacobian.nonsingular_iff _).mpr
  constructor
  · rw [WeierstrassCurve.Jacobian.equation_iff]
    simp only [G1.Law.curveOf, zero_mul, add_zero]
    exact sub_eq_zero.mpr he
  · simp only [G1.Law.curveOf, zero_mul, zero_add]
    simp only [mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_ne_zero]
    exact hd.imp id Or.inl

theorem double_zeroz (p : G2) (hz : p.z = 0) : p.double.z = 0 := by
  have h : FieldOps.isZero p.z = true := Fp2.isZero_iff.mpr hz
  rw [G1.double, if_pos h]
  exact hz

theorem add_zeroz (p q : G2) (hp : p.z = 0) (hq : q.z = 0) : (G1.add p q).z = 0 := by
  have h : FieldOps.isZero p.z = true := Fp2.isZero_iff.mpr hp
  simp only [G1.add, h, if_true, hq]

theorem round_zeroz (k bit : Nat) (p acc : G2) (hp : p.z = 0) (ha : acc.z = 0) :
    (round k bit p acc).z = 0 := by
  apply add_zeroz _ _ (double_zeroz acc ha)
  split
  · exact hp
  · rfl

theorem run_zeroz (k n : Nat) (p acc : G2) (hp : p.z = 0) (ha : acc.z = 0) :
    (run k p n acc).z = 0 := by
  induction n generalizing acc with
  | zero => exact ha
  | succ n ih => exact ih _ (round_zeroz k n p acc hp ha)

theorem reference_zeroz (k : Nat) (p : G2) (hp : p.z = 0) : (reference k p).z = 0 :=
  add_zeroz _ _ (run_zeroz k 256 p G1.zero hp rfl) rfl

theorem mulNat_zeroz (k : Nat) (p : G2) (hp : p.z = 0) : (G1.mulNat p k).z = 0 := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    rw [G1.mulNat_def]
    split
    · rfl
    · rename_i hk
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
      have hh := ih (k / 2) hlt p.double (double_zeroz p hp)
      split
      · exact add_zeroz p _ hp hh
      · exact hh

theorem reference_projective_infinity (k : Nat) (p : G2) (hp : p.z = 0) :
    G1.projectiveEq (reference k p) (G1.mulNat p k) = true := by
  have h1 : FieldOps.isZero (reference k p).z = true := Fp2.isZero_iff.mpr (reference_zeroz k p hp)
  have h2 : FieldOps.isZero (G1.mulNat p k).z = true := Fp2.isZero_iff.mpr (mulNat_zeroz k p hp)
  simp only [G1.projectiveEq, h1, h2, if_true]

theorem reference_projective_all (k : Nat) (p : G2) (hk : k < 2^256)
    (hp : Crypto.BlsG2Double.onCurve p) :
    G1.projectiveEq (reference k p) (G1.mulNat p k) = true := by
  rcases hp with hz | he
  · exact reference_projective_infinity k p hz
  · by_cases hz : p.z = 0
    · exact reference_projective_infinity k p hz
    · exact reference_projective k p (valid_of_finite_onCurve p hz he) hk

#print axioms reference_projective_all
end Crypto.BlsG2Mul
