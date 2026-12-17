import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Validation

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

theorem reference_status (capacity : Nat) (q : Request) :
    let r := reference capacity q
    (r.1 = 0 ↔ r.2.isSome = true) ∧ (r.1 = 1 ↔ capacity < required q) := by
  unfold reference
  split
  · rename_i small
    exact ⟨by decide,iff_of_true rfl small⟩
  · rename_i enough
    simp only [enough,iff_false]
    split
    · decide
    split
    · decide
    split
    · decide
    split
    · decide
    split
    · decide
    split <;> simp

#print axioms reference_status
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
