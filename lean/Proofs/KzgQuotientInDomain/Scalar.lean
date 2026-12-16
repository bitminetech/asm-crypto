import Reference.KzgQuotientInDomain
import Proofs.KzgBatchInverse.Scalar
import Proofs.KzgDomain.Reference

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography (Montgomery)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encoded_canonical modulus_agrees
  decode_encodeValue encode_decodeValue radix)
open Crypto.Kzg.FrSub (modulus)

theorem add (a b : Fr) :
    (encodeValue a + encodeValue b) % modulus = encodeValue (a + b) := by
  simp only [encodeValue,Fr.val_add,modulus_agrees]
  rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod_mod, Nat.mod_add_mod]

theorem cancel (a b : Fr) : (a - b) + b = a := by
  apply Montgomery.toZMod_injective
  rw [Montgomery.toZMod_add,Montgomery.toZMod_sub,sub_add_cancel]

theorem sub (a b : Fr) :
    (encodeValue a + modulus - encodeValue b) % modulus = encodeValue (a - b) := by
  have s := add (a - b) b
  rw [cancel] at s
  have x := encoded_canonical a
  have y := encoded_canonical b
  have z := encoded_canonical (a - b)
  unfold modulus at *
  omega

theorem same (a b : Fr) : encodeValue a = encodeValue b ↔ (a == b) = true := by
  rw [beq_iff_eq]
  exact ⟨fun h => by simpa only [decode_encodeValue] using congrArg decodeValue h,
    congrArg encodeValue⟩

#print axioms sub
end Crypto.Kzg.QuotientInDomain
