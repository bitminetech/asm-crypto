import Reference.KzgFrSub
import Reference.KzgFrInverse

namespace Crypto.Kzg.FrAdd

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fr)

/-- Add the raw representatives in the scalar field. Multiplication by the
    Montgomery radix commutes with this addition. -/
def reference (left right : ScalarBytes) : Nat :=
  (Fr.ofNat (ofLE left) + Fr.ofNat (ofLE right)).val

def referenceBytes (left right : ScalarBytes) : ScalarBytes :=
  toLE 32 (reference left right)

theorem reference_modular (left right : ScalarBytes)
    (validLeft : ofLE left < modulus) (validRight : ofLE right < modulus) :
    reference left right = (ofLE left + ofLE right) % modulus := by
  unfold reference
  rw [Fr.val_add, Fr.val_ofNat_of_lt validLeft, Fr.val_ofNat_of_lt validRight]
  rfl

theorem reference_canonical (left right : ScalarBytes) : reference left right < modulus :=
  Fr.val_lt _

/-- Decoding the raw addition with the inverse of the assembly radix gives
    the EthLib sum of the decoded operands. -/
theorem decode_reference (left right : ScalarBytes)
    (validLeft : ofLE left < modulus) (validRight : ofLE right < modulus) :
    FrInverse.decode (referenceBytes left right) = FrInverse.decode left + FrInverse.decode right := by
  have fits : reference left right < 256 ^ 32 :=
    Nat.lt_trans (reference_canonical left right) (by decide)
  have bytes : ofLE (referenceBytes left right) = reference left right := by
    rw [referenceBytes, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt fits]
  apply Fr.ext
  simp only [FrInverse.decode, FrInverse.decodeValue, bytes, reference_modular left right validLeft validRight,
    Fr.val_add, Fr.val_ofNat, FrInverse.modulus_agrees, Nat.mod_mod]
  simp only [Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mul]

end Crypto.Kzg.FrAdd
