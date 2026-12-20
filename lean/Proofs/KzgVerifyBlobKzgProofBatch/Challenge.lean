import Proofs.KzgBatchImages.Workspace
import Reference.KzgChallenge

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Challenge

open EthLib.Cryptography.Kzg (KZGCommitment KZGProof blsFieldToBytes computeVerifyKzgProofBatchChallenge)
open EthLib.Cryptography.Kzg.Constants
open EthLib.Cryptography.Bls (Fr)
open EthLib.Base.ByteOrder (toBE toLE)
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.BatchImages.Workspace

abbrev Row := (KZGCommitment × Fr) × (Fr × KZGProof)

def appendRow (acc : ByteArray) : Row → ByteArray :=
  fun ((commitment, z), (y, proof)) =>
    acc ++ ⟨commitment.bytes.toArray⟩ ++ ⟨(blsFieldToBytes z).toArray⟩ ++
      ⟨(blsFieldToBytes y).toArray⟩ ++ ⟨proof.bytes.toArray⟩

def header (n : Nat) : ByteArray :=
  RANDOM_CHALLENGE_KZG_BATCH_DOMAIN ++ ⟨(toBE 8 FIELD_ELEMENTS_PER_BLOB).toArray⟩ ++
    ⟨(toBE 8 n).toArray⟩

def transcript (cs : Array KZGCommitment) (zs ys : Array Fr) (ps : Array KZGProof) :=
  ((cs.zip zs).zip (ys.zip ps)).foldl appendRow (header cs.size)

theorem header_size (n : Nat) : (header n).size = 32 := by
  have domain : RANDOM_CHALLENGE_KZG_BATCH_DOMAIN.size = 16 := by decide +kernel
  have width (k : Nat) : (⟨(toBE 8 k).toArray⟩ : ByteArray).size = 8 := by simp [ByteArray.size]
  simp only [header, ByteArray.size_append, domain, width]

theorem append_size (data : ByteArray) (row : Row) :
    (appendRow data row).size = data.size + 160 := by
  rcases row with ⟨⟨c,z⟩,⟨y,p⟩⟩
  have bytes {n : Nat} (v : Vector UInt8 n) : (⟨v.toArray⟩ : ByteArray).size = n := v.size_toArray
  simp only [appendRow, ByteArray.size_append, bytes]

theorem fold_size (rows : List Row) (acc : ByteArray) :
    (rows.foldl appendRow acc).size = acc.size + 160 * rows.length := by
  induction rows generalizing acc with
  | nil => simp
  | cons row tail ih =>
    rw [List.foldl_cons, ih, append_size, List.length_cons, Nat.mul_succ]
    omega

variable (cs : Array KZGCommitment) (zs ys : Array Fr) (ps : Array KZGProof)

theorem upstream :
    Fr.hashToBlsField (transcript cs zs ys ps) = computeVerifyKzgProofBatchChallenge cs zs ys ps := by
  rfl

/-- Only the 24-byte header and payload belong to the SHA input object. -/
def message : Crypto.Reference.ByteList :=
  ⟨56 + 160 * cs.size, 24, transcript cs zs ys ps⟩

variable (hz : zs.size = cs.size) (hy : ys.size = cs.size) (hp : ps.size = cs.size)
include hz hy hp

theorem message_size : (message cs zs ys ps).bytes.size = 32 + 160 * cs.size := by
  unfold message transcript
  rw [← Array.foldl_toList, fold_size, header_size]
  simp [hz,hy,hp]

theorem message_fits : (message cs zs ys ps).WellFormed := by
  have size := message_size cs zs ys ps hz hy hp
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 56 + 160 * cs.size ∧
    (message cs zs ys ps).bytes.size ≤ 56 + 160 * cs.size - 24
  omega

theorem digest_call_result (extent : 24 + 131072 * cs.size < 2^64) :
    Crypto.Kzg.FrFromDigest.referenceBytes (Crypto.Reference.sha256 (message cs zs ys ps)).2 =
      toLE 32 ((computeVerifyKzgProofBatchChallenge cs zs ys ps).val * 2 ^ 256 % modulus) := by
  let payload := transcript cs zs ys ps
  have bound : payload.size < 2 ^ 61 := by
    change (message cs zs ys ps).bytes.size < 2 ^ 61
    rw [message_size cs zs ys ps hz hy hp]
    omega
  have digest : (Crypto.Reference.sha256 (message cs zs ys ps)).2 =
      EthLib.Cryptography.Hash.Sha256.hash32 payload := by
    change (if 2 ^ 61 ≤ payload.size then _ else _) = _
    exact if_neg (Nat.not_le.mpr bound)
  have bytes : (EthLib.Cryptography.Hash.Sha256.hash32 payload).toList =
      (EthLib.Cryptography.Hash.sha256 payload).data.toList := rfl
  rw [digest, ← upstream]
  unfold Crypto.Kzg.FrFromDigest.referenceBytes Crypto.Kzg.FrFromDigest.referenceValue
    Crypto.Kzg.FrFromDigest.digestValue Fr.hashToBlsField
  rw [bytes, Fr.val_ofNat, show Fr.modulus = modulus from rfl, Nat.mod_mul_mod]

omit hz hy hp in
theorem buffers {r : Crypto.Baseline.Region} {capacity : Nat} (h : Ready r capacity cs.size) :
    let off := blobData cs.size
    let len := (message cs zs ys ps).size
    Usable r off len ∧ Usable r (off + len) 32 ∧
    (slot r off len).Disjoint (slot r (off + len) 32) ∧
    off + len + 32 = blobMsm cs.size := by
  have := h.space
  simp only [message, blobMsm, blobData]
  exact ⟨h.usable _ _ (by omega) (by omega), h.usable _ _ (by omega) (by omega),
    h.separate (by omega) (by omega), by omega⟩

#print axioms message_fits
#print axioms digest_call_result
#print axioms buffers

end Crypto.Kzg.VerifyBlobKzgProofBatch.Challenge
