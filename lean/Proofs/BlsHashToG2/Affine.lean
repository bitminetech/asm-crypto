import Reference.BlsHashToG2
import Proofs.BlsG2Add.Arithmetic
import Proofs.BlsG2Affine.Arithmetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000

namespace Crypto.BlsHashToG2
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography (FieldOps)
open Crypto.BlsG2Neg (Point)

theorem scaled (a b c d : Fp2) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a * b⁻¹ = c * d⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact (div_eq_div_iff hb hd).mpr h

theorem projected (p q : G2) (h : G1.projectiveEq p q = true) :
    p.isInfinity = q.isInfinity ∧ p.toAffine = q.toAffine := by
  unfold G1.projectiveEq at h
  change FieldOps.isZero p.z = FieldOps.isZero q.z ∧ _
  by_cases hp : FieldOps.isZero p.z = true
  · rw [if_pos hp] at h
    change FieldOps.isZero q.z = true at h
    exact ⟨hp.trans h.symm,by unfold G1.toAffine; rw [if_pos hp,if_pos h]⟩
  rw [if_neg hp] at h
  by_cases hq : FieldOps.isZero q.z = true
  · rw [if_pos hq] at h
    contradiction
  rw [if_neg hq,Bool.and_eq_true,BlsG2Add.equal_iff,BlsG2Add.equal_iff] at h
  refine ⟨(Bool.eq_false_iff.mpr hp).trans (Bool.eq_false_iff.mpr hq).symm,?_⟩
  change ¬p.z.isZero = true at hp
  change ¬q.z.isZero = true at hq
  have x : p.z ≠ 0 := mt Fp2.isZero_iff.mpr hp
  have y : q.z ≠ 0 := mt Fp2.isZero_iff.mpr hq
  have xx := mul_ne_zero x x
  have yy := mul_ne_zero y y
  have hx := scaled _ _ _ _ xx yy h.1
  have hy := scaled _ _ _ _ (mul_ne_zero xx x) (mul_ne_zero yy y) h.2
  simp only [mul_inv] at hx hy
  change ¬FieldOps.isZero p.z = true at hp
  change ¬FieldOps.isZero q.z = true at hq
  unfold G1.toAffine
  rw [if_neg hp,if_neg hq]
  exact Prod.ext hx hy

theorem decode_eq (p : Point) : BlsG2Affine.decode p = BlsG2Double.decode p := rfl

theorem affine (p : Point) (q : G2) (h : G1.projectiveEq (BlsG2Double.decode p) q = true) :
    (BlsG2Double.decode p).isInfinity = q.isInfinity ∧
    (BlsFp6Mul.toFp2 (BlsG2Affine.reference p).1,
      BlsFp6Mul.toFp2 (BlsG2Affine.reference p).2) = q.toAffine := by
  obtain ⟨inf,xy⟩ := projected _ _ h
  exact ⟨inf,(BlsG2Affine.reference_decoded p).trans xy⟩

#print axioms scaled
#print axioms projected
#print axioms decode_eq
#print axioms affine

end Crypto.BlsHashToG2
