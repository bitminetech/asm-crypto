import Reference.BlsG2MulNegX
import Proofs.BlsG2Mul.Curve

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG2MulNegX
open EthLib.Cryptography.Bls (G1 G2 blsX Fp2)
open EthLib.Cryptography (FieldOps)

theorem parameter_eq : blsX = 0xd201000000010000 := rfl

private theorem negate_eq (p q : G2) (h : G1.projectiveEq p q = true) :
    G1.projectiveEq (G1.neg p) (G1.neg q) = true := by
  simp only [G1.projectiveEq, G1.neg] at h ⊢
  split at h
  · rename_i hz
    simpa only [hz, if_true] using h
  · rename_i hz
    rw [if_neg hz]
    split at h
    · contradiction
    · rename_i hn
      rw [if_neg hn, Bool.and_eq_true]
      rw [Bool.and_eq_true] at h
      obtain ⟨x, y⟩ := h
      refine ⟨x, ?_⟩
      rw [neg_mul, neg_mul]
      exact Fp2.beq_iff_eq.mpr (congrArg Neg.neg (Fp2.beq_iff_eq.mp y))

theorem reference_agrees (p : G2) (curve : BlsG2Double.onCurve p) :
    agrees p (positive p) (negative p) := by
  have h := BlsG2Mul.reference_projective_all blsX p (by decide +kernel) curve
  exact ⟨h, negate_eq _ _ h⟩

#print axioms reference_agrees
end Crypto.BlsG2MulNegX
