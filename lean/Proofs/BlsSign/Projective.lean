import Proofs.BlsSign.Hash
import Proofs.BlsG2Mul.Curve

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign

set_option maxHeartbeats 3600000
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (G1 G2 Fp2)
open Crypto.BlsG2Mul (Valid twist two_ne)

theorem finite_valid {p q : G2} (h : G1.projectiveEq p q = true)
    (v : Valid q) (nz : p.z ≠ 0) : Valid p := by
  have x : ¬ FieldOps.isZero p.z = true := mt Fp2.isZero_iff.mp nz
  have y : ¬ FieldOps.isZero q.z = true := by
    intro z
    rw [G1.projectiveEq,if_neg x,if_pos z] at h
    contradiction
  have qnz : q.z ≠ 0 := mt Fp2.isZero_iff.mpr y
  have he := (BlsHashToG2Point.valid_curve v).resolve_left qnz
  rw [G1.projectiveEq,if_neg x,if_neg y,Bool.and_eq_true,
    BlsG2Add.equal_iff,BlsG2Add.equal_iff] at h
  apply BlsG2Mul.valid_of_finite_onCurve _ nz
  apply mul_right_cancel₀ (pow_ne_zero 6 qnz)
  calc
    p.y ^ 2 * q.z ^ 6 = (p.y * (q.z * q.z * q.z))^2 := by ring
    _ = (q.y * (p.z * p.z * p.z))^2 := by rw [h.2]
    _ = q.y ^ 2 * p.z ^ 6 := by ring
    _ = (q.x * (p.z * p.z))^3 + G2.bTwist * p.z ^ 6 * q.z ^ 6 := by rw [he]; ring
    _ = (p.x * (q.z * q.z))^3 + G2.bTwist * p.z ^ 6 * q.z ^ 6 := by rw [h.1]
    _ = (p.x ^ 3 + G2.bTwist * p.z ^ 6) * q.z ^ 6 := by ring

theorem multiply {p q : G2} (h : G1.projectiveEq p q = true)
    (v : Valid q) (k : Nat) (hk : k < 2^256) :
    G1.projectiveEq (BlsG2Mul.reference k p) (G1.mulNat q k) = true := by
  by_cases nz : p.z = 0
  · have z : FieldOps.isZero p.z = true := Fp2.isZero_iff.mpr nz
    rw [G1.projectiveEq,if_pos z] at h
    have left : FieldOps.isZero (BlsG2Mul.reference k p).z = true :=
      Fp2.isZero_iff.mpr (BlsG2Mul.reference_zeroz k p nz)
    rw [G1.projectiveEq,if_pos left]
    exact Fp2.isZero_iff.mpr (BlsG2Mul.mulNat_zeroz k q (Fp2.isZero_iff.mp h))
  have vp := finite_valid h v nz
  have agree := (G1.Law.projectiveEq_eq_true_iff_toPoint_eq Fp2.embedding twist vp v).mp h
  have left : Valid (BlsG2Mul.reference k p) :=
    G1.Law.valid_add Fp2.embedding twist two_ne
      (BlsG2Mul.run_valid k 256 p G1.zero vp (G1.Law.valid_zero _ _)) (G1.Law.valid_zero _ _)
  have right := G1.Law.valid_mulNat Fp2.embedding twist two_ne v k
  apply (G1.Law.projectiveEq_eq_true_iff_toPoint_eq Fp2.embedding twist left right).mpr
  refine (BlsG2Mul.reference_toPoint k p vp hk).trans ?_
  unfold BlsG2Mul.toPoint
  rw [G1.Law.toPoint_mulNat _ _ two_ne vp, G1.Law.toPoint_mulNat _ _ two_ne v, agree]

theorem compressed {p q : G2} (h : G1.projectiveEq p q = true) :
    G2.compress p = G2.compress q := by
  obtain ⟨inf,aff⟩ := BlsHashToG2.projected p q h
  unfold G2.compress
  rw [inf,aff]

#print axioms finite_valid
#print axioms multiply
#print axioms compressed

end Crypto.BlsSign
