import Reference.KzgComputeVerifyCellKzgProofBatchChallenge
import Proofs.KzgCellChallenge.Capacity

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

/-- Valid list extents bound the sum before the three ISAs add the fixed
workspace in units of 8192 bytes. No bound on the byte requirement is needed. -/
theorem count_exact (m n : Nat) (cm : 24 + 48 * m < 2^64) (cn : 24 + 8 * n < 2^64) :
    (BitVec.ofNat 64 m + BitVec.ofNat 64 n + 256#64).toNat = m + n + 256 := by
  have sum : BitVec.ofNat 64 m + BitVec.ofNat 64 n + 256#64 =
      BitVec.ofNat 64 (m + n + 256) := by simp only [BitVec.ofNat_add]
  rw [sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem blocks_exact (m n : Nat) (capacity : BitVec 64)
    (cm : 24 + 48 * m < 2^64) (cn : 24 + 8 * n < 2^64) :
    (capacity >>> 13).toNat < (BitVec.ofNat 64 m + BitVec.ofNat 64 n + 256#64).toNat ↔
      capacity.toNat < 2097152 + 8192 * (m + n) := by
  rw [count_exact m n cm cn, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem capacity_gate (q : Request) (capacity : BitVec 64)
    (cm : 24 + 48 * q.m < 2^64) (cn : 24 + 8 * q.n < 2^64) :
    (capacity >>> 13).toNat < (BitVec.ofNat 64 q.m + BitVec.ofNat 64 q.n + 256#64).toNat ↔
      capacity.toNat < required q :=
  blocks_exact q.m q.n capacity cm cn

theorem oversized (m n : Nat) (capacity : BitVec 64)
    (cm : 24 + 48 * m < 2^64) (cn : 24 + 8 * n < 2^64)
    (large : 2^64 ≤ 2097152 + 8192 * (m + n)) :
    (capacity >>> 13).toNat < (BitVec.ofNat 64 m + BitVec.ofNat 64 n + 256#64).toNat :=
  (blocks_exact m n capacity cm cn).mpr (Nat.lt_of_lt_of_le capacity.isLt large)

/-- The pointer table precedes the nested hash workspace. All offsets
include the outer scratch header. -/
theorem workspace_fits (q : Request) (capacity : Nat) (fit : required q ≤ capacity) :
    2296 + 8 * q.m + CellChallenge.scratchBytes q.m q.n ≤ capacity := by
  rw [CellChallenge.scratch_size]
  unfold required at fit
  omega

theorem transcript_fits (q : Request) (capacity : Nat) (fit : required q ≤ capacity)
    (extent : capacity ≤ 2^62) : 48 + 48 * q.m + 2112 * q.n < 2^61 := by
  unfold required at fit
  omega

#print axioms blocks_exact
#print axioms oversized
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
