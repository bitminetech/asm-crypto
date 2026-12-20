import Reference.KzgBatchResult

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs

open EthLib.Cryptography.Kzg (TrustedSetup Cell KZGProof recoverCellsAndKzgProofs)
open Crypto.Reference.KzgCellIndices
open BatchResult

structure Input where
  setup : TrustedSetup
  indices : List IndexBytes
  cells : Array Cell
  capacity : Nat

def reference (v : Input) : BitVec 64 × Option (Array Cell × Array KZGProof) :=
  run v.capacity (required 0) fun _ =>
    recoverCellsAndKzgProofs v.setup (v.indices.map indexValue).toArray v.cells

theorem mismatch (v : Input) (space : required 0 ≤ v.capacity)
    (bad : v.cells.size ≠ v.indices.length) : reference v = (15, none) := by
  rw [reference, run, if_neg (Nat.not_lt.mpr space), recoverCellsAndKzgProofs,
      if_pos (by simpa using bad)]
  rfl

theorem count_error (v : Input) (space : required 0 ≤ v.capacity)
    (lengths : v.cells.size = v.indices.length)
    (bad : v.indices.length < 64 ∨ 128 < v.indices.length) :
    reference v = (if v.indices.length < 64 then 19 else 20, none) := by
  rw [reference, run, if_neg (Nat.not_lt.mpr space), recoverCellsAndKzgProofs,
      if_neg (by simp [lengths])]
  simp only [List.size_toArray, List.length_map]
  have half : EthLib.Cryptography.Kzg.Constants.CELLS_PER_EXT_BLOB / 2 = 64 := rfl
  have full : EthLib.Cryptography.Kzg.Constants.CELLS_PER_EXT_BLOB = 128 := rfl
  rw [half, full]
  by_cases h : v.indices.length < 64
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h, gt_iff_lt, if_pos (bad.resolve_left h)]
    rfl

theorem invalid_index (v : Input) (space : required 0 ≤ v.capacity)
    (lengths : v.cells.size = v.indices.length)
    (lo : 64 ≤ v.indices.length) (hi : v.indices.length ≤ 128)
    (bad : check v.indices = .cellIndex) : reference v = (16, none) := by
  rw [reference, run, if_neg (Nat.not_lt.mpr space),
      upstream_recovery_rejects _ _ _ (by simpa using lengths)
        (by simp only [List.size_toArray, List.length_map]; exact lo)
        (by simp only [List.size_toArray, List.length_map]; exact hi) bad]
  rfl

#print axioms mismatch
#print axioms count_error
#print axioms invalid_index

end Crypto.Kzg.RecoverCellsAndKzgProofs
