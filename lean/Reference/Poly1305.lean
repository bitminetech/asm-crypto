import Reference.SHA256
import EthLib.Cryptography.Proofs.ChaCha20Poly1305

namespace Crypto.Reference

open EthLib.Base (packBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce Tag ChaCha20Poly1305Error)

abbrev poly1305 (key : Key) (message : ByteList) : Tag :=
  EthLib.Cryptography.ChaCha20Poly1305.poly1305 key message.bytes

/-- These statuses follow the shared assembly ABI. The length errors of
EthLib are excluded by the portable caller's length contract. -/
inductive ChaCha20AeadResult where
  | ok (output : ByteList)
  | bufferTooSmall
  | authenticationFailed
  | lengthError (error : ChaCha20Poly1305Error)

def ChaCha20AeadResult.status : ChaCha20AeadResult → Option Nat
  | .ok _ => some 0
  | .bufferTooSmall => some 1
  | .authenticationFailed => some 6
  | .lengthError _ => none

def ChaCha20AeadResult.output : ChaCha20AeadResult → Option ByteList
  | .ok bytes => some bytes
  | _ => none

def chachaSealRequired (plaintext : ByteArray) : Nat := 24 + plaintext.size + 16

def chachaOpenRequired (sealed : ByteArray) : Nat := 24 + (sealed.size - 16)

def sealedCiphertext (sealed : ByteArray) : ByteArray :=
  sealed.extract 0 (sealed.size - 16)

def sealedTag (sealed : ByteArray) : Tag :=
  Vector.ofFn fun i => sealed[sealed.size - 16 + i.val]!

def chacha20AeadEncrypt (key : Key) (nonce : Nonce) (plaintext aad : ByteList)
    (capacity : Nat) : ChaCha20AeadResult :=
  if capacity < chachaSealRequired plaintext.bytes then .bufferTooSmall
  else match EthLib.Cryptography.ChaCha20Poly1305.encrypt key nonce aad.bytes plaintext.bytes with
    | .ok (ciphertext, tag) => .ok ⟨capacity, 24, ciphertext ++ packBytes tag⟩
    | .error e => .lengthError e

def chacha20AeadDecrypt (key : Key) (nonce : Nonce) (sealed aad : ByteList)
    (capacity : Nat) : ChaCha20AeadResult :=
  if sealed.bytes.size < 16 then .authenticationFailed
  else if capacity < chachaOpenRequired sealed.bytes then .bufferTooSmall
  else match EthLib.Cryptography.ChaCha20Poly1305.decrypt key nonce aad.bytes
      (sealedCiphertext sealed.bytes) (sealedTag sealed.bytes) with
    | .ok plaintext => .ok ⟨capacity, 24, plaintext⟩
    | .error .authenticationFailed => .authenticationFailed
    | .error e => .lengthError e

theorem chacha20_open_short (key : Key) (nonce : Nonce) (sealed aad : ByteList) (capacity : Nat)
    (short : sealed.bytes.size < 16) :
    chacha20AeadDecrypt key nonce sealed aad capacity = .authenticationFailed := by
  simp only [chacha20AeadDecrypt, if_pos short]

theorem chacha20_open_bad_tag (key : Key) (nonce : Nonce) (sealed aad : ByteList) (capacity : Nat)
    (hasTag : 16 ≤ sealed.bytes.size) (room : chachaOpenRequired sealed.bytes ≤ capacity)
    (lengths : EthLib.Cryptography.ChaCha20Poly1305.checkLengths aad.bytes.size
      (sealedCiphertext sealed.bytes).size = .ok ())
    (mismatch : EthLib.Cryptography.ChaCha20Poly1305.poly1305
      (EthLib.Cryptography.ChaCha20Poly1305.poly1305Key key nonce)
      (EthLib.Cryptography.ChaCha20Poly1305.macData aad.bytes (sealedCiphertext sealed.bytes)) ≠
        sealedTag sealed.bytes) :
    chacha20AeadDecrypt key nonce sealed aad capacity = .authenticationFailed := by
  rw [chacha20AeadDecrypt, if_neg (Nat.not_lt.mpr hasTag), if_neg (Nat.not_lt.mpr room)]
  rw [EthLib.Cryptography.ChaCha20Poly1305.decrypt_eq_error_of_tag_ne _ _ _ _ _ lengths mismatch]

end Crypto.Reference
