import Proofs.HMACSHA256.Reference

namespace Crypto.Reference

/-- The boundary adapter preserves the pinned HMAC on success and reports the
literal ABI status for insufficient scratch independently of the input bytes. -/
theorem hmacSha256_entry_reference (key message : ByteList) (capacity : Nat) :
    (capacity < 96 + message.bytes.size →
      hmacSha256 key message capacity = .bufferTooSmall ∧
      (hmacSha256 key message capacity).status = 1) ∧
    (96 + message.bytes.size ≤ capacity →
      hmacSha256 key message capacity =
        .ok (EthLib.Cryptography.Hash.Hmac.hmac32 key.bytes message.bytes)
          (hmacInner message (hmacKey key) capacity) ∧
      (hmacSha256 key message capacity).status = 0) := by
  constructor
  · intro short
    have result := hmacSha256_insufficient key message capacity short
    exact ⟨result, by rw [result]; rfl⟩
  · intro room
    have result : hmacSha256 key message capacity =
        .ok (EthLib.Cryptography.Hash.Hmac.hmac32 key.bytes message.bytes)
          (hmacInner message (hmacKey key) capacity) := by
      unfold hmacSha256
      exact if_neg (Nat.not_lt.mpr room)
    exact ⟨result, by rw [result]; rfl⟩

end Crypto.Reference
