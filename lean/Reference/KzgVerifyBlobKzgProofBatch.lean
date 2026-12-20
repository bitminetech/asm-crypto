import Reference.KzgBatchResult

set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

open EthLib.Cryptography.Kzg (TrustedSetup Blob Bytes48 verifyBlobKzgProofBatch)
open BatchResult

structure Input where
  setup : TrustedSetup
  blobs : Array Blob
  commitments : Array Bytes48
  proofs : Array Bytes48
  capacity : Nat

def reference (v : Input) : BitVec 64 × Option Bool :=
  run v.capacity (required v.blobs.size) fun _ =>
    verifyBlobKzgProofBatch v.setup v.blobs v.commitments v.proofs

theorem mismatch (v : Input) (space : required v.blobs.size ≤ v.capacity)
    (bad : v.commitments.size ≠ v.blobs.size ∨ v.proofs.size ≠ v.blobs.size) :
    reference v = (15, none) := by
  rw [reference, run, if_neg (Nat.not_lt.mpr space), verifyBlobKzgProofBatch]
  by_cases h : v.commitments.size ≠ v.blobs.size
  · rw [if_pos h]
    rfl
  · rw [if_neg h, if_pos (bad.resolve_left h)]
    rfl

#print axioms mismatch

end Crypto.Kzg.VerifyBlobKzgProofBatch
