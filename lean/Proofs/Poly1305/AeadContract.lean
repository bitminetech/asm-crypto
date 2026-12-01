import Proofs.Poly1305.Composition

namespace Crypto.Poly1305

open Crypto.Reference (ByteList ChaCha20AeadResult)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce checkLengths)

inductive AeadMode
  | seal
  | openPacket
  deriving DecidableEq

def AeadMode.ciphertextSize (mode : AeadMode) (text : ByteArray) : Nat :=
  match mode with
  | .seal => text.size
  | .openPacket => text.size - 16

def AeadMode.outputSize (mode : AeadMode) (text : ByteArray) : Nat :=
  match mode with
  | .seal => text.size + 16
  | .openPacket => text.size - 16

def AeadMode.minimumCapacity : AeadMode → Nat
  | .seal => 40
  | .openPacket => 24

def AeadMode.required (mode : AeadMode) (text : ByteArray) : Nat :=
  mode.minimumCapacity + mode.ciphertextSize text

theorem required_output (mode : AeadMode) (text : ByteArray) :
    mode.required text = 24 + mode.outputSize text := by
  cases mode <;> simp [AeadMode.required, AeadMode.minimumCapacity, AeadMode.ciphertextSize, AeadMode.outputSize] <;> omega

def AeadMode.reference (mode : AeadMode) (key : Key) (nonce : Nonce) (text aad : ByteList) (capacity : Nat) :
    ChaCha20AeadResult :=
  match mode with
  | .seal => Crypto.Reference.chacha20AeadEncrypt key nonce text aad capacity
  | .openPacket => Crypto.Reference.chacha20AeadDecrypt key nonce text aad capacity

theorem AeadMode.reference_capacity (mode : AeadMode) (key : Key) (nonce : Nonce) (text aad : ByteList)
    (capacity : Nat) {value : ByteList}
    (output : (mode.reference key nonce text aad capacity).output = some value) : value.size = capacity := by
  cases mode
  · change (Crypto.Reference.chacha20AeadEncrypt key nonce text aad capacity).output = some value at output
    unfold Crypto.Reference.chacha20AeadEncrypt at output
    split at output
    · cases output
    · cases code : EthLib.Cryptography.ChaCha20Poly1305.encrypt key nonce aad.bytes text.bytes with
      | error err => rw [code] at output; cases output
      | ok pair =>
        obtain ⟨cipher, tag⟩ := pair
        rw [code] at output
        have eq : (⟨capacity, 24, cipher ++ EthLib.Base.packBytes tag⟩ : ByteList) = value := Option.some.inj output
        rw [← eq]
  · change (Crypto.Reference.chacha20AeadDecrypt key nonce text aad capacity).output = some value at output
    unfold Crypto.Reference.chacha20AeadDecrypt at output
    split at output
    · cases output
    · split at output
      · cases output
      · cases code : EthLib.Cryptography.ChaCha20Poly1305.decrypt key nonce aad.bytes
          (Crypto.Reference.sealedCiphertext text.bytes) (Crypto.Reference.sealedTag text.bytes) with
        | error err => cases err <;> rw [code] at output <;> cases output
        | ok plain =>
          rw [code] at output
          have eq : (⟨capacity, 24, plain⟩ : ByteList) = value := Option.some.inj output
          rw [← eq]

def AeadMode.hasTag (mode : AeadMode) (text : ByteArray) : Prop :=
  mode = .openPacket → 16 ≤ text.size

theorem AeadMode.reference_small (mode : AeadMode) (key : Key) (nonce : Nonce) (text aad : ByteList)
    (capacity : Nat) (tag : mode.hasTag text.bytes) (small : capacity < mode.required text.bytes) :
    mode.reference key nonce text aad capacity = .bufferTooSmall := by
  cases mode
  · have insufficient : capacity < Crypto.Reference.chachaSealRequired text.bytes := by
      unfold Crypto.Reference.chachaSealRequired
      simpa [AeadMode.required, AeadMode.minimumCapacity, AeadMode.ciphertextSize, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using small
    simp [AeadMode.reference, Crypto.Reference.chacha20AeadEncrypt, insufficient]
  · have insufficient : capacity < Crypto.Reference.chachaOpenRequired text.bytes := small
    have enoughTag := tag rfl
    simp [AeadMode.reference, Crypto.Reference.chacha20AeadDecrypt, Nat.not_lt.mpr enoughTag, insufficient]

theorem AeadMode.valid_lengths (mode : AeadMode) (aad text : ByteArray)
    (aadFits : aad.size < 2 ^ 64) (counter : mode.ciphertextSize text ≤ (2 ^ 32 - 1) * 64) :
    checkLengths aad.size (mode.ciphertextSize text) = .ok () := by
  simp only [checkLengths, if_neg (Nat.not_le.mpr aadFits), if_neg (Nat.not_lt.mpr counter)]

theorem cipher_chunks_count (n : Nat) (limit : n ≤ (2 ^ 32 - 1) * 64) :
    1 + (n + 63) / 64 ≤ 2 ^ 32 := by omega

theorem word_difference_of_fit (a b : Word) (fits : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le fits

end Crypto.Poly1305
