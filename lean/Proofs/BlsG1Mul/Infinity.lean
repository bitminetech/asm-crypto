import Proofs.BlsG1Mul.Finite

set_option autoImplicit false

namespace Crypto.BlsG1Mul
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Cryptography (FieldOps)

theorem double_zeroz (p : G1 Fp) (hz : p.z = 0) : p.double.z = 0 := by
  have h : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr hz
  rw [G1.double, if_pos h]
  exact hz

theorem add_zeroz (p q : G1 Fp) (hp : p.z = 0) (hq : q.z = 0) : (p.add q).z = 0 := by
  have h : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr hp
  simp only [G1.add, h, if_true, hq]

theorem round_zeroz (k bit : Nat) (p acc : G1 Fp) (hp : p.z = 0) (ha : acc.z = 0) :
    (round k bit p acc).z = 0 := by
  apply add_zeroz _ _ (double_zeroz acc ha)
  split
  · exact hp
  · rfl

theorem run_zeroz (k n : Nat) (p acc : G1 Fp) (hp : p.z = 0) (ha : acc.z = 0) :
    (run k p n acc).z = 0 := by
  induction n generalizing acc with
  | zero => exact ha
  | succ n ih => exact ih _ (round_zeroz k n p acc hp ha)

theorem reference_zeroz (k : Nat) (p : G1 Fp) (hp : p.z = 0) : (reference k p).z = 0 :=
  add_zeroz _ _ (run_zeroz k 256 p G1.zero hp rfl) rfl

theorem mulNat_zeroz (k : Nat) (p : G1 Fp) (hp : p.z = 0) : (G1.mulNat p k).z = 0 := by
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

theorem reference_projective_infinity (k : Nat) (p : G1 Fp) (hp : p.z = 0) :
    G1.projectiveEq (reference k p) (G1.mulNat p k) = true := by
  have h1 : FieldOps.isZero (reference k p).z = true := Fp.isZero_iff.mpr (reference_zeroz k p hp)
  have h2 : FieldOps.isZero (G1.mulNat p k).z = true := Fp.isZero_iff.mpr (mulNat_zeroz k p hp)
  simp only [G1.projectiveEq, h1, h2, if_true]

theorem reference_projective_all (k : Nat) (p : G1 Fp) (hk : k < 2^256)
    (hp : Crypto.BlsG1Double.onCurve p) :
    G1.projectiveEq (reference k p) (G1.mulNat p k) = true := by
  rcases hp with hz | he
  · exact reference_projective_infinity k p hz
  · by_cases hz : p.z = 0
    · exact reference_projective_infinity k p hz
    · exact reference_projective_finite k p hk hz he

#print axioms reference_projective_all
end Crypto.BlsG1Mul
