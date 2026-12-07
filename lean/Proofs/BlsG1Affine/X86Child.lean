import Proofs.BlsG1Affine.X86Stages
import Proofs.BlsG1Affine.X86Multiply

namespace Crypto.BlsG1Affine.X86_64

open X86 Crypto.Baseline

def childBound : Operation → Nat
  | .multiply .. => BlsFpMul.X86_64.code.length
  | .inverse _ => BlsFpInverse.X86_64.instructionBound

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem child_pair : ChildPair childBound := by
  intro base c d site off s t left right ctxL ctxR readyL readyR _ equal member allowed
  have writable := supported_writable allowed
  rcases site with ⟨i, op⟩
  cases op with
  | multiply a b =>
    have policy : a.buffer ≠ .output ∧ b.buffer ≠ .output := by
      have h := allowed
      simp only [supported, Operation.firstInput, Operation.secondInput, Option.all_some,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    exact multiply_pair c d i a b left right ctxL ctxR member writable policy.1 policy.2
      (readyL.second b rfl) (readyR.second b rfl) equal
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR member readyL.first readyR.first equal

end Crypto.BlsG1Affine.X86_64
