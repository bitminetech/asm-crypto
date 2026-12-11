import Reference.KzgFrInverse

namespace Crypto.Kzg.FrCanonical

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrMul (radixInverse)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- Convert a little-endian Montgomery representative to its scalar value. -/
def referenceBytes (a : ScalarBytes) : ScalarBytes :=
  toLE 32 (EthLib.Cryptography.Bls.Fr.val (Crypto.Kzg.FrInverse.decode a))

theorem multiply_one (a : ScalarBytes) :
    Crypto.Kzg.FrMul.referenceBytes a (toLE 32 1) = referenceBytes a := by
  simp [Crypto.Kzg.FrMul.referenceBytes, Crypto.Kzg.FrMul.referenceValue, referenceBytes,
    EthLib.Base.ByteOrder.ofLE_toLE, Crypto.Kzg.FrInverse.decode, Crypto.Kzg.FrInverse.decodeValue,
    EthLib.Cryptography.Bls.Fr.val_ofNat, Crypto.Kzg.FrInverse.modulus_agrees]

theorem decoded_lt (a : ScalarBytes) : (Crypto.Kzg.FrInverse.decode a).val < modulus := by
  rw [Crypto.Kzg.FrInverse.decode, Crypto.Kzg.FrInverse.decodeValue,
    EthLib.Cryptography.Bls.Fr.val_ofNat, Crypto.Kzg.FrInverse.modulus_agrees, Nat.mod_mod]
  exact Nat.mod_lt _ (by decide +kernel)

theorem reference_bounded (a : ScalarBytes) : ofLE (referenceBytes a) < modulus := by
  rw [referenceBytes, EthLib.Base.ByteOrder.ofLE_toLE,
    Nat.mod_eq_of_lt ((decoded_lt a).trans (by decide +kernel : modulus < 256 ^ 32))]
  exact decoded_lt a

end Crypto.Kzg.FrCanonical
