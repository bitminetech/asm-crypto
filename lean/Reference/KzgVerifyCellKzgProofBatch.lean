import Reference.KzgBatchResult

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch

open EthLib.Cryptography.Kzg (TrustedSetup Cell Bytes48 verifyCellKzgProofBatch)
open Crypto.Reference.KzgCellIndices
open BatchResult

structure Input where
  setup : TrustedSetup
  commitments : Array Bytes48
  indices : List IndexBytes
  cells : Array Cell
  proofs : Array Bytes48
  capacity : Nat

def reference (v : Input) : BitVec 64 × Option Bool :=
  run v.capacity (required v.commitments.size) fun _ =>
    verifyCellKzgProofBatch v.setup v.commitments (v.indices.map indexValue).toArray v.cells v.proofs

theorem mismatch (v : Input) (space : required v.commitments.size ≤ v.capacity)
    (bad : v.cells.size ≠ v.commitments.size ∨ v.proofs.size ≠ v.commitments.size ∨
      v.indices.length ≠ v.commitments.size) : reference v = (15, none) := by
  rw [reference, run, if_neg (Nat.not_lt.mpr space), verifyCellKzgProofBatch]
  by_cases hc : v.cells.size ≠ v.commitments.size
  · rw [if_pos hc]
    rfl
  rw [if_neg hc]
  by_cases hp : v.proofs.size ≠ v.commitments.size
  · rw [if_pos hp]
    rfl
  rw [if_neg hp, if_pos (by simpa using ((bad.resolve_left hc).resolve_left hp))]
  rfl

theorem invalid_index (v : Input) (space : required v.commitments.size ≤ v.capacity)
    (hc : v.cells.size = v.commitments.size) (hp : v.proofs.size = v.commitments.size)
    (hi : v.indices.length = v.commitments.size) (bad : check v.indices = .cellIndex) :
    reference v = (16, none) := by
  rw [reference, run, if_neg (Nat.not_lt.mpr space),
      upstream_batch_rejects _ _ _ _ _ hc hp (by simpa using hi) bad]
  rfl

#print axioms mismatch
#print axioms invalid_index

end Crypto.Kzg.VerifyCellKzgProofBatch
