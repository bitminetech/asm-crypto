import Reference.KzgVerifyBlobKzgProofBatch
import Reference.KzgRecoverCellsAndKzgProofs

set_option autoImplicit false
namespace Crypto.Kzg.BatchImages

open BatchResult

/-- In the blob guard the stride of a valid list is large enough to
bound the scratch requirement. Recovery uses the same formula with n = 0. -/
def BlobCount (n : BitVec 64) : Prop := 24 + 131072 * n.toNat < 2^64

theorem blob_count {n offset size : BitVec 64} (header : 24 ≤ offset.toNat)
    (fits : offset.toNat + 131072 * n.toNat ≤ size.toNat) : BlobCount n := by
  unfold BlobCount
  omega

theorem required_word (n : BitVec 64) (fits : BlobCount n) :
    ((n <<< 13) + 2097152#64).toNat = required n.toNat := by
  unfold BlobCount at fits
  unfold required
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (n.toNat * 8192 % 2^64 + 2097152) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega : n.toNat * 8192 < 2^64),
    Nat.mod_eq_of_lt (by omega : n.toNat * 8192 + 2097152 < 2^64)]
  omega

def rejects (cap n : BitVec 64) : Prop := cap.toNat < ((n <<< 13) + 2097152#64).toNat

instance (cap n : BitVec 64) : Decidable (rejects cap n) := by unfold rejects; infer_instance

theorem rejects_iff (cap n : BitVec 64) (fits : BlobCount n) :
    rejects cap n ↔ cap.toNat < required n.toNat := by
  unfold rejects
  rw [required_word n fits]

theorem blob_short (v : VerifyBlobKzgProofBatch.Input) (n cap : BitVec 64) (fits : BlobCount n)
    (capacity : v.capacity = cap.toNat) (count : v.blobs.size = n.toNat)
    (lt : cap.toNat < ((n <<< 13) + 2097152#64).toNat) :
    VerifyBlobKzgProofBatch.reference v = (1, none) := by
  apply short
  rw [capacity, count, ← required_word n fits]
  exact lt

theorem recovery_short (v : RecoverCellsAndKzgProofs.Input) (cap : BitVec 64)
    (capacity : v.capacity = cap.toNat) (lt : cap.toNat < 2097152) :
    RecoverCellsAndKzgProofs.reference v = (1, none) := by
  apply short
  rw [capacity]
  exact lt

#print axioms required_word
#print axioms blob_short
#print axioms recovery_short

end Crypto.Kzg.BatchImages
