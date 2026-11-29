import Reference.HKDFSHA256
import Proofs.HMACSHA256.Reference

namespace Crypto.Reference

open EthLib.Cryptography.Hash

theorem hkdfExtract_success (salt ikm : ByteList) (capacity : Nat)
    (room : hmacScratchRequired ikm ≤ capacity) :
    hkdfExtract salt ikm capacity =
      .ok (Hmac.hmac32 salt.bytes ikm.bytes) (hmacInner ikm (hmacKey salt) capacity) := by
  simp [hkdfExtract, hmacSha256, Nat.not_lt.mpr room]

theorem hkdfExtract_insufficient (salt ikm : ByteList) (capacity : Nat)
    (short : capacity < hmacScratchRequired ikm) :
    hkdfExtract salt ikm capacity = .bufferTooSmall :=
  hmacSha256_insufficient salt ikm capacity short

theorem hkdfExtract_ethlib (salt ikm : ByteList) :
    EthLib.Base.packBytes (Hmac.hmac32 salt.bytes ikm.bytes) = Hkdf.extract salt.bytes ikm.bytes := by
  apply ByteArray.ext
  rfl

theorem hkdfExpand_ethlib (prk info : ByteArray) (length : Nat)
    (keyLength : 32 ≤ prk.size) (lengthBound : length ≤ hkdfMaxLength) :
    Hkdf.expand prk info length = .ok (hkdfExpandBytes prk info length) := by
  exact Hkdf.expand_eq keyLength lengthBound

@[simp] theorem hkdfExpandBytes_size (prk info : ByteArray) (length : Nat) :
    (hkdfExpandBytes prk info length).size = length := by
  have size := Hkdf.blocks_size prk info (hkdfBlockCount length)
  change (Hkdf.blocks prk info (hkdfBlockCount length)).size = 32 * hkdfBlockCount length at size
  have room : length ≤ 32 * hkdfBlockCount length := by
    unfold hkdfBlockCount
    omega
  simp [hkdfExpandBytes, ByteArray.size_extract, size, Nat.min_eq_left room]

@[simp] theorem hkdfBlockMessage_size (prk info : ByteArray) (iteration : Nat) :
    (hkdfBlockMessage prk info iteration).size = (if iteration = 0 then 0 else 32) + info.size + 1 := by
  cases iteration with
  | zero => simp [hkdfBlockMessage, Hkdf.block, ByteArray.size_append]; rfl
  | succ i => simp [hkdfBlockMessage, Hkdf.block, ByteArray.size_append, Hmac.hmac_size]; rfl

@[simp] theorem hkdfBlockInner_size (prk info : ByteList) (iteration capacity : Nat) :
    (hkdfBlockInner prk info iteration capacity).bytes.size =
      64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1) := by
  simp only [hkdfBlockInner, ByteArray.size_append, Hmac.xorPad_size, Hmac.blockKey_size, hkdfBlockMessage_size,
    Sha256.BLOCK_SIZE_BYTES]

theorem hkdfBlockInner_layout (prk info : ByteList) (iteration capacity : Nat)
    (room : hkdfExpandScratchRequired info ≤ capacity) :
    (hkdfBlockInner prk info iteration capacity).WellFormed := by
  unfold hkdfExpandScratchRequired at room
  rw [ByteList.WellFormed, hkdfBlockInner_size]
  by_cases first : iteration = 0
  · simp [hkdfBlockInner, first]
    omega
  · simp [hkdfBlockInner, first]
    omega

theorem hkdfBlockFinish (prk info : ByteList) (iteration capacity : Nat) :
    EthLib.Base.packBytes (hmacFinish (hkdfBlockInner prk info iteration capacity) (hmacKey prk)) =
      Hkdf.block prk.bytes info.bytes (iteration + 1) := by
  rw [hmacFinish, Sha256.packBytes_hash32, pack_hmacKey]
  rfl

theorem hkdfExpand_layout (prk info : ByteList) (length capacity : Nat)
    (room : hkdfExpandOutputRequired length ≤ capacity) :
    (⟨capacity, 24, hkdfExpandBytes prk.bytes info.bytes length⟩ : ByteList).WellFormed := by
  unfold hkdfExpandOutputRequired at room
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ capacity ∧
    (hkdfExpandBytes prk.bytes info.bytes length).size ≤ capacity - 24
  rw [hkdfExpandBytes_size]
  omega

end Crypto.Reference
