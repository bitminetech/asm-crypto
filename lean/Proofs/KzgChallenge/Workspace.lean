import Reference.KzgChallenge
import Proofs.HMACSHA256.RegionSlice
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Kzg.Challenge

open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList appended_bytes regionSlice)
open EthLib.Cryptography.Kzg (Blob Bytes48)

def workspace (base : Address) : Region := ⟨base, 131232⟩
def hashInput (base : Address) : Region := regionSlice (workspace base) 0 131200
def hashOutput (base : Address) : Region := regionSlice (workspace base) 131200 32
def transcriptBytes (base : Address) : Region := regionSlice (workspace base) 24 131152
def untouchedRoom (base : Address) : Region := regionSlice (workspace base) 131176 24

theorem hash_regions_disjoint (base : Address) (valid : (workspace base).Valid) :
    (hashInput base).Disjoint (hashOutput base) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 131232; decide)

theorem success_writes_skip_room (base : Address) (valid : (workspace base).Valid) :
    (regionSlice (workspace base) 0 131176).Disjoint (untouchedRoom base) ∧
      (untouchedRoom base).Disjoint (hashOutput base) := by
  constructor <;> exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 131232; decide)

theorem prefix_words :
    transcriptPrefix = ⟨#[
      0x46, 0x53, 0x42, 0x4c, 0x4f, 0x42, 0x56, 0x45,
      0x52, 0x49, 0x46, 0x59, 0x5f, 0x56, 0x31, 0x5f,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]⟩ := by
  rfl

theorem encoded_workspace (m : Arm64.Memory) (work : Address) (blob : Blob) (commitment : Bytes48)
    (size : m.read64 work = 131200#64)
    (offset : m.read64 (work + 8#64) = 24#64)
    (count : m.read64 (work + 16#64) = 131152#64)
    (prefixAt : ∀ i : Fin 32,
      m.read8 (work + 24#64 + BitVec.ofNat 64 i.val) = transcriptPrefix[i.val]!.toBitVec)
    (blobAt : ∀ i : Fin 131072,
      m.read8 (work + 56#64 + BitVec.ofNat 64 i.val) = (ByteArray.mk blob.toArray)[i.val]!.toBitVec)
    (commitmentAt : ∀ i : Fin 48,
      m.read8 (work + 131128#64 + BitVec.ofNat 64 i.val) =
        (ByteArray.mk commitment.toArray)[i.val]!.toBitVec) :
    EncodedByteList m work (message blob commitment) := by
  let blobBytes := ByteArray.mk blob.toArray
  let commitmentBytes := ByteArray.mk commitment.toArray
  have blobSize : blobBytes.size = 131072 := blob.size_toArray
  have commitmentSize : commitmentBytes.size = 48 := commitment.size_toArray
  refine ⟨size, offset, ?_, ?_⟩
  · rw [message_size]
    exact count
  · intro i
    change m.read8 (work + BitVec.ofNat 64 (24 + i.val)) =
      ((transcriptPrefix ++ blobBytes) ++ commitmentBytes)[i.val]!.toBitVec
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine appended_bytes m (work + 24#64) (transcriptPrefix ++ blobBytes) commitmentBytes ?_ ?_ i
    · intro j
      refine appended_bytes m (work + 24#64) transcriptPrefix blobBytes ?_ ?_ j
      · intro k
        exact prefixAt ⟨k.val, prefix_size ▸ k.isLt⟩
      · intro k
        rw [prefix_size, BitVec.add_assoc work]
        exact blobAt ⟨k.val, blobSize ▸ k.isLt⟩
    · intro j
      rw [ByteArray.size_append, prefix_size, blobSize, BitVec.add_assoc work]
      exact commitmentAt ⟨j.val, commitmentSize ▸ j.isLt⟩

end Crypto.Kzg.Challenge
