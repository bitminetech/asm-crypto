import Proofs.KzgBatchImages.Entry
import Reference.KzgVerifyBlobKzgProofBatch
import Reference.KzgVerifyCellKzgProofBatch
import Reference.KzgRecoverCellsAndKzgProofs

set_option autoImplicit false
namespace Crypto.Kzg.BatchImages

/-- Each comparison uses the count of the first list as its expected length. -/
inductive CountField where
  | blobCommitments
  | blobProofs
  | cells
  | cellProofs
  | indices
  | receivedCells

namespace CountField
open BatchResult (required)

def wrapper : CountField → Wrapper
  | .blobCommitments | .blobProofs => .blob
  | .cells | .cellProofs | .indices => .cell
  | .receivedCells => .recover

def Request (k : CountField) : Type :=
  match k.wrapper with
  | .blob => VerifyBlobKzgProofBatch.Input
  | .cell => VerifyCellKzgProofBatch.Input
  | .recover => RecoverCellsAndKzgProofs.Input

def expected : (k : CountField) → k.Request → Nat
  | .blobCommitments | .blobProofs => fun v => v.blobs.size
  | .cells | .cellProofs | .indices => fun v => v.commitments.size
  | .receivedCells => fun v => v.indices.length

def observed : (k : CountField) → k.Request → Nat
  | .blobCommitments => fun v => v.commitments.size
  | .blobProofs => fun v => v.proofs.size
  | .cells => fun v => v.cells.size
  | .cellProofs => fun v => v.proofs.size
  | .indices => fun v => v.indices.length
  | .receivedCells => fun v => v.cells.size

def Enough : (k : CountField) → k.Request → Prop
  | .blobCommitments | .blobProofs => fun v => required v.blobs.size ≤ v.capacity
  | .cells | .cellProofs | .indices => fun v => required v.commitments.size ≤ v.capacity
  | .receivedCells => fun v => required 0 ≤ v.capacity

def Rejects : (k : CountField) → k.Request → BitVec 64 → Prop
  | .blobCommitments | .blobProofs => fun v rc => VerifyBlobKzgProofBatch.reference v = (rc, none)
  | .cells | .cellProofs | .indices => fun v rc => VerifyCellKzgProofBatch.reference v = (rc, none)
  | .receivedCells => fun v rc => RecoverCellsAndKzgProofs.reference v = (rc, none)

theorem unequal (k : CountField) (v : k.Request) (space : k.Enough v)
    (bad : k.observed v ≠ k.expected v) : k.Rejects v 15 := by
  cases k
  · exact VerifyBlobKzgProofBatch.mismatch v space (.inl bad)
  · exact VerifyBlobKzgProofBatch.mismatch v space (.inr bad)
  · exact VerifyCellKzgProofBatch.mismatch v space (.inl bad)
  · exact VerifyCellKzgProofBatch.mismatch v space (.inr (.inl bad))
  · exact VerifyCellKzgProofBatch.mismatch v space (.inr (.inr bad))
  · exact RecoverCellsAndKzgProofs.mismatch v space bad

#print axioms unequal
end CountField
end Crypto.Kzg.BatchImages
