import Reference.BlsSecretKey
import Proofs.KzgFrFromBytes.Compare

namespace Crypto.BlsSecretKey

open Crypto.P256.ModAdd (Words B subLimbs)
open Crypto.Kzg.FrSub (modulusWords modulus_words_value)
open Crypto.Kzg.FrFromDigest (digestAt digestWords digest_words_value)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open EthLib.Cryptography.Bls (Fr)

def anyWord (words : Words) : BitVec 64 :=
  (words.low ||| words.midLow) ||| (words.midHigh ||| words.high)

theorem any_word_zero (words : Words) : anyWord words = 0 ↔ words.value = 0 := by
  obtain ⟨a, b, c, d⟩ := words
  have mask : (a ||| b) ||| (c ||| d) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    change ((a ||| b) ||| (c ||| d) = 0#64) ↔ _
    rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, and_assoc]
    rfl
  have zero_iff (w : BitVec 64) : w = 0 ↔ w.toNat = 0 := by
    constructor
    · rintro rfl
      rfl
    · exact fun zero => BitVec.eq_of_toNat_eq zero
  change ((a ||| b) ||| (c ||| d) = 0) ↔ _
  rw [mask, zero_iff a, zero_iff b, zero_iff c, zero_iff d]
  simp only [Words.value, B, Nat.reducePow]
  omega

theorem key_words (m : Arm64.Memory) (a : BitVec 64) :
    (digestWords m a).value = keyValue (digestAt m a) := digest_words_value m a

theorem check_key (m : Arm64.Memory) (a : BitVec 64) :
    (anyWord (digestWords m a) ≠ 0 ∧ (subLimbs (digestWords m a) modulusWords).2 = true) ↔
      keyValue (digestAt m a) ≠ 0 ∧ keyValue (digestAt m a) < Fr.modulus := by
  simp only [ne_eq, any_word_zero, borrow_limbs, key_words, modulus_words_value]
  rfl

end Crypto.BlsSecretKey
