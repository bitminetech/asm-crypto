import Reference.KzgFrFromBytes
import Proofs.KzgFrFromDigest.Encoding
import Proofs.KzgFrSub.Limbs

namespace Crypto.Kzg.FrFromBytes

open Crypto.P256.ModAdd (Words B subWord subWord_value subLimbs subLimbs_value)
open Crypto.Kzg.FrSub (modulus modulusWords modulus_words_value)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digestWords digest_words_value)

theorem borrow_word (a b : BitVec 64) (carry : Bool) :
    (subWord a b carry).2 = true ↔ a.toNat < b.toNat + carry.toNat := by
  have relation := subWord_value a b carry
  have bound := (subWord a b carry).1.isLt
  cases bit : (subWord a b carry).2 <;> simp [bit, B] at relation bound ⊢ <;> omega

theorem borrow_limbs (a b : Words) : (subLimbs a b).2 = true ↔ a.value < b.value := by
  have relation := subLimbs_value a b
  have bound := (subLimbs a b).1.value_lt
  cases bit : (subLimbs a b).2 <;> simp [bit, B] at relation bound ⊢ <;> omega

theorem canonical_test (memory : Arm64.Memory) (address : BitVec 64) :
    (subLimbs (digestWords memory address) modulusWords).2 = true ↔
      digestValue (digestAt memory address) < modulus := by
  rw [borrow_limbs, digest_words_value, modulus_words_value]

end Crypto.Kzg.FrFromBytes
