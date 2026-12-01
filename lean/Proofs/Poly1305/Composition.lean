import Proofs.Poly1305.MessageMemory
import Proofs.Poly1305.Multiply

namespace Crypto.Poly1305

open Crypto.ChaCha20 (readBytes)
open Crypto.Reference (ByteList)
open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce Tag clampR poly1305Accumulator poly1305 poly1305Key macData checkLengths crypt)

def keyAddend (key : Key) : Nat :=
  ofLE (Vector.ofFn fun i : Fin 16 => key[16 + i.val]'(by omega))

def aeadAccumulator (r0 r1 : Nat) (aad ciphertext : ByteArray) : Nat :=
  let withAad := nativeAbsorb r0 r1 0 (messageChunks aad) true
  let withCiphertext := nativeAbsorb r0 r1 withAad (messageChunks ciphertext) true
  nativeAbsorb r0 r1 withCiphertext (messageChunks (aeadLengthBlock aad ciphertext)) true

theorem aeadAccumulator_reference (r0 r1 : Nat) (aad ciphertext : ByteArray) (clamped : r1 % 4 = 0) :
    aeadAccumulator r0 r1 aad ciphertext % modulus =
      poly1305Accumulator (r0 + radix * r1) (macData aad ciphertext) := by
  have bound : poly1305Accumulator (r0 + radix * r1) (macData aad ciphertext) < modulus :=
    EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator_lt _ _
  have eq := aead_native_accumulator r0 r1 aad ciphertext clamped
  dsimp only at eq
  rwa [Nat.mod_eq_of_lt bound] at eq

theorem mac_tag (key : Key) (message : ByteArray) (r0 r1 s : Nat)
    (r : r0 + radix * r1 = clampR key) (clamped : r1 % 4 = 0) (addend : s = keyAddend key) :
    toLE 16 (macAccumulator r0 r1 message % modulus + s) = poly1305 key message := by
  rw [macAccumulator_reference r0 r1 message clamped, r, addend]
  rfl

theorem aead_tag (key : Key) (nonce : Nonce) (aad ciphertext : ByteArray) (r0 r1 s : Nat)
    (r : r0 + radix * r1 = clampR (poly1305Key key nonce)) (clamped : r1 % 4 = 0)
    (addend : s = keyAddend (poly1305Key key nonce)) :
    toLE 16 (aeadAccumulator r0 r1 aad ciphertext % modulus + s) =
      poly1305 (poly1305Key key nonce) (macData aad ciphertext) := by
  rw [aeadAccumulator_reference r0 r1 aad ciphertext clamped, r, addend]
  rfl

theorem tag_compare_limbs (a b c d : Word) :
    ((a ^^^ c) ||| (b ^^^ d)) = 0#64 ↔ a = c ∧ b = d := by
  constructor
  · intro zero
    have bits (i : Nat) : a.getLsbD i = c.getLsbD i ∧ b.getLsbD i = d.getLsbD i := by
      have h := congrArg (fun value : Word => value.getLsbD i) zero
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h
      change (a.getLsbD i ^^ c.getLsbD i || b.getLsbD i ^^ d.getLsbD i) = false at h
      cases aBit : a.getLsbD i <;> cases bBit : b.getLsbD i <;>
        cases cBit : c.getLsbD i <;> cases dBit : d.getLsbD i <;> simp_all
    exact ⟨BitVec.eq_of_getLsbD_eq (fun i _ => (bits i).1), BitVec.eq_of_getLsbD_eq (fun i _ => (bits i).2)⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem tag_compare_bytes (a b : Arm64.Memory) (p q : Word) :
    (((a.read64 p) ^^^ (b.read64 q)) ||| ((a.read64 (p + 8#64)) ^^^ (b.read64 (q + 8#64)))) = 0#64 ↔
      readBytes a p 16 = readBytes b q 16 := by
  rw [tag_compare_limbs]
  constructor
  · intro ⟨low, high⟩
    rw [read128_encode a p, read128_encode b q, read128_words, read128_words, low, high]
  · intro bytes
    have both := congrArg (ofLE (n := 16)) bytes
    rw [read128_words, read128_words] at both
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      have low := congrArg (· % radix) both
      simpa only [packWords_low] using low
    · apply BitVec.eq_of_toNat_eq
      have high := congrArg (· / radix) both
      simpa only [packWords_high] using high

theorem aead_lengths (aad text : ByteArray)
    (a : aad.size < 2 ^ 64) (b : text.size ≤ (2 ^ 32 - 1) * 64) :
    checkLengths aad.size text.size = .ok () := by
  simp only [checkLengths, if_neg (Nat.not_le.mpr a), if_neg (Nat.not_lt.mpr b)]

theorem seal_from_calls (key : Key) (nonce : Nonce) (plaintext aad : ByteList) (capacity : Nat)
    (room : Crypto.Reference.chachaSealRequired plaintext.bytes ≤ capacity)
    (lengths : checkLengths aad.bytes.size plaintext.bytes.size = .ok ())
    (ciphertext : ByteArray) (encrypted : crypt key 1 nonce plaintext.bytes = .ok ciphertext)
    (tag : Tag) (authenticated : tag = poly1305 (poly1305Key key nonce) (macData aad.bytes ciphertext)) :
    Crypto.Reference.chacha20AeadEncrypt key nonce plaintext aad capacity =
      .ok ⟨capacity, 24, ciphertext ++ packBytes tag⟩ := by
  simp [Crypto.Reference.chacha20AeadEncrypt, Nat.not_lt.mpr room,
    EthLib.Cryptography.ChaCha20Poly1305.encrypt, lengths, encrypted, authenticated]
  rfl

theorem open_from_calls (key : Key) (nonce : Nonce) (sealed aad : ByteList) (capacity : Nat)
    (hasTag : 16 ≤ sealed.bytes.size) (room : Crypto.Reference.chachaOpenRequired sealed.bytes ≤ capacity)
    (lengths : checkLengths aad.bytes.size (Crypto.Reference.sealedCiphertext sealed.bytes).size = .ok ())
    (tag : Tag) (authenticated : tag = poly1305 (poly1305Key key nonce)
      (macData aad.bytes (Crypto.Reference.sealedCiphertext sealed.bytes)))
    (accepts : tag = Crypto.Reference.sealedTag sealed.bytes)
    (plaintext : ByteArray) (decrypted : crypt key 1 nonce (Crypto.Reference.sealedCiphertext sealed.bytes) = .ok plaintext) :
    Crypto.Reference.chacha20AeadDecrypt key nonce sealed aad capacity = .ok ⟨capacity, 24, plaintext⟩ := by
  have same : poly1305 (poly1305Key key nonce) (macData aad.bytes (Crypto.Reference.sealedCiphertext sealed.bytes)) =
      Crypto.Reference.sealedTag sealed.bytes := authenticated.symm.trans accepts
  simp [Crypto.Reference.chacha20AeadDecrypt, Nat.not_lt.mpr hasTag, Nat.not_lt.mpr room,
    EthLib.Cryptography.ChaCha20Poly1305.decrypt, lengths, same, decrypted]
  rfl

end Crypto.Poly1305
