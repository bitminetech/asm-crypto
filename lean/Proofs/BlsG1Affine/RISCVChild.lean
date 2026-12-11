import Proofs.BlsG1Affine.RISCVStages
import Proofs.BlsG1Affine.RISCVMultiply

namespace Crypto.BlsG1Affine.RISCV64

def childBound : Operation → Nat
  | .multiply .. => BlsFpMul.RISCV64.StandardCall.stagedCode.length
  | .inverse _ => BlsFpInverse.RISCV64.Standard.instructionBound

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem child_pair : ChildPair childBound := by
  intro base c d site off s t left right ctxL ctxR readyL readyR pc equal _ allowed even
  have writable := supported_writable allowed
  rcases site with ⟨i, op⟩
  cases op with
  | multiply a b =>
    have policy : (a.buffer ≠ .output ∧ b.buffer ≠ .output) ∧ (i ≠ a ∧ i ≠ b) := by
      have h := allowed
      simp only [supported, Operation.firstInput, Operation.secondInput, Option.all_some,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    exact multiply_pair c d i a b left right ctxL ctxR even writable policy.1.1 policy.1.2 policy.2.1 policy.2.2
      (readyL.second b rfl) (readyR.second b rfl) equal
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR even readyL.first readyR.first pc equal

end Crypto.BlsG1Affine.RISCV64
