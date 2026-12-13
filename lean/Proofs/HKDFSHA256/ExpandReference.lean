import Proofs.HKDFSHA256.Reference

namespace Crypto.Reference

open EthLib.Cryptography.Hash

/-- Expand admits short PRKs by supplying their HMAC-equivalent zero-padded keys to EthLib. -/
def hkdfExpandKey (prk : ByteArray) : ByteArray :=
  if prk.size < 32 then prk ++ ⟨Array.replicate (32 - prk.size) 0⟩ else prk

private theorem hkdfExpandKey_size (prk : ByteArray) : 32 ≤ (hkdfExpandKey prk).size := by
  unfold hkdfExpandKey
  split
  · rw [ByteArray.size_append]
    change 32 ≤ prk.size + (Array.replicate (32 - prk.size) (0 : UInt8)).size
    rw [Array.size_replicate]
    omega
  · omega

private theorem hkdfExpandKey_block (prk : ByteArray) :
    Hmac.blockKey (hkdfExpandKey prk) = Hmac.blockKey prk := by
  by_cases short : prk.size < 32
  · rw [hkdfExpandKey, if_pos short]
    apply Hmac.blockKey_append_zeros
    change prk.size + (32 - prk.size) ≤ 64
    omega
  · rw [hkdfExpandKey, if_neg short]

private theorem expandBlocks_congr {prk key : ByteArray} (same : Hmac.blockKey prk = Hmac.blockKey key)
    (info previous : ByteArray) (counter count : Nat) :
    Hkdf.expandBlocks prk info previous counter count =
      Hkdf.expandBlocks key info previous counter count := by
  induction count generalizing previous counter with
  | zero => rfl
  | succ count ih =>
    have tag (msg : ByteArray) : Hmac.hmac prk msg = Hmac.hmac key msg := by
      simp only [Hmac.hmac, same]
    simp only [Hkdf.expandBlocks, tag, ih]

theorem hkdfExpand_ethlib_admitted (prk info : ByteArray) (length : Nat)
    (lengthBound : length ≤ hkdfMaxLength) :
    Hkdf.expand (hkdfExpandKey prk) info length = .ok (hkdfExpandBytes prk info length) := by
  have enough : ¬ (hkdfExpandKey prk).size < Hkdf.HASH_LEN := by
    exact Nat.not_lt.mpr (hkdfExpandKey_size prk)
  have bounded : ¬ 255 * Hkdf.HASH_LEN < length := Nat.not_lt.mpr lengthBound
  rw [Hkdf.expand, if_neg enough, if_neg bounded]
  change Except.ok
    ((Hkdf.expandBlocks (hkdfExpandKey prk) info ByteArray.empty 1 (hkdfBlockCount length)).extract 0 length)
    = .ok (hkdfExpandBytes prk info length)
  rw [expandBlocks_congr (hkdfExpandKey_block prk)]
  rw [hkdfExpandBytes, Hkdf.expandBlocks_empty]

theorem hkdfExpandKey_unchanged (prk : ByteArray) (keyLength : 32 ≤ prk.size) :
    hkdfExpandKey prk = prk := by
  rw [hkdfExpandKey, if_neg (Nat.not_lt.mpr keyLength)]

theorem hkdfExpand_ethlib_raw (prk info : ByteArray) (length : Nat)
    (keyLength : 32 ≤ prk.size) (lengthBound : length ≤ hkdfMaxLength) :
    Hkdf.expand prk info length = .ok (hkdfExpandBytes prk info length) := by
  simpa only [hkdfExpandKey_unchanged prk keyLength] using hkdfExpand_ethlib_admitted prk info length lengthBound

theorem hkdfExpand_ethlib_short (prk info : ByteArray) (length : Nat) (short : prk.size < 32) :
    Hkdf.expand prk info length = .error (.keyTooShort prk.size) := by
  exact if_pos short

theorem hkdfExpand_ethlib_length (prk info : ByteArray) (length : Nat) (long : hkdfMaxLength < length) :
    Hkdf.expand (hkdfExpandKey prk) info length = .error (.outputTooLong length) := by
  have enough : ¬ (hkdfExpandKey prk).size < Hkdf.HASH_LEN :=
    Nat.not_lt.mpr (hkdfExpandKey_size prk)
  rw [Hkdf.expand, if_neg enough, if_pos (show 255 * Hkdf.HASH_LEN < length from long)]

theorem hkdfExpand_length_status (prk info : ByteList) (length scratch output : Nat)
    (long : hkdfMaxLength < length) :
    (hkdfExpand prk info length scratch output).status = 2 := by
  simp [hkdfExpand, long, HkdfExpandResult.status]

theorem hkdfExpand_short_buffer_status (prk info : ByteList) (length scratch output : Nat)
    (bounded : length ≤ hkdfMaxLength)
    (short : scratch < hkdfExpandScratchRequired info ∨ output < hkdfExpandOutputRequired length) :
    (hkdfExpand prk info length scratch output).status = 1 := by
  simp [hkdfExpand, Nat.not_lt.mpr bounded, short, HkdfExpandResult.status]

theorem hkdfExpand_ok_status (prk info : ByteList) (length scratch output : Nat)
    (bounded : length ≤ hkdfMaxLength) (scratchRoom : hkdfExpandScratchRequired info ≤ scratch)
    (outputRoom : hkdfExpandOutputRequired length ≤ output) :
    (hkdfExpand prk info length scratch output).status = 0 := by
  simp [hkdfExpand, Nat.not_lt.mpr bounded, Nat.not_lt.mpr scratchRoom, Nat.not_lt.mpr outputRoom,
    HkdfExpandResult.status]

/-- The public length limit is checked first, even when the raw upstream
call would reject the short PRK first or either supplied output extent is too small. -/
theorem hkdfExpand_status_priority (prk info : ByteList) (length scratch output : Nat) :
    (hkdfExpand prk info length scratch output).status =
      if 8160 < length then 2
      else if scratch < 129 + info.bytes.size ∨ output < 24 + length then 1 else 0 := by
  by_cases long : 8160 < length
  · rw [if_pos long]
    exact hkdfExpand_length_status prk info length scratch output long
  · rw [if_neg long]
    by_cases short : scratch < 129 + info.bytes.size ∨ output < 24 + length
    · rw [if_pos short]
      exact hkdfExpand_short_buffer_status prk info length scratch output (Nat.le_of_not_gt long) short
    · rw [if_neg short]
      simp only [not_or, Nat.not_lt] at short
      exact hkdfExpand_ok_status prk info length scratch output (Nat.le_of_not_gt long) short.1 short.2

end Crypto.Reference
