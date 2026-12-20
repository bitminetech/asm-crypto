import Reference.KzgVerifyCellKzgProofBatch

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch

open BatchResult

/-- The stored count is bounded by the independently readable commitment
list extent. This bound does not require the scratch byte count to fit a word. -/
def CountFits (n : BitVec 64) : Prop := 24 + 48 * n.toNat < 2^64

theorem fits_of_list {n offset size : BitVec 64} (header : 24 ≤ offset.toNat)
    (fits : offset.toNat + 48 * n.toNat ≤ size.toNat) : CountFits n := by
  unfold CountFits
  omega

theorem capacity_test (cap n : BitVec 64) (fits : CountFits n) :
    (cap >>> 13).toNat < (n + 256#64).toNat ↔ cap.toNat < required n.toNat := by
  unfold CountFits at fits
  have bound : n.toNat + 256 < 2^64 := by omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  change cap.toNat / 8192 < (n.toNat + 256) % 2^64 ↔ _
  rw [Nat.mod_eq_of_lt bound]
  unfold required
  omega

theorem short_result (v : Input) (cap n : BitVec 64) (fits : CountFits n)
    (capacity : v.capacity = cap.toNat) (count : v.commitments.size = n.toNat)
    (shortage : (cap >>> 13).toNat < (n + 256#64).toNat) : reference v = (1, none) := by
  apply short
  rw [capacity, count]
  exact (capacity_test cap n fits).mp shortage

theorem sufficient_result (v : Input) (cap n : BitVec 64) (fits : CountFits n)
    (capacity : v.capacity = cap.toNat) (count : v.commitments.size = n.toNat)
    (enough : (n + 256#64).toNat ≤ (cap >>> 13).toNat) : (reference v).1 ≠ 1 := by
  apply sufficient
  rw [capacity, count]
  exact Nat.le_of_not_lt (mt (capacity_test cap n fits).mpr (Nat.not_lt.mpr enough))

#print axioms capacity_test
#print axioms short_result
#print axioms sufficient_result

end Crypto.Kzg.VerifyCellKzgProofBatch
