import Proofs.KzgFrInverse.Scalar
import Reference.KzgFrPow
import EthLib.Base.Proofs.ByteOrder

set_option autoImplicit false

namespace Crypto.Kzg.FrPow

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

theorem reference_canonical (base exponent : ScalarBytes) :
    ofLE (referenceBytes base exponent) < modulus := by
  unfold referenceBytes FrInverse.encode
  rw [ofLE_toLE, Nat.mod_eq_of_lt]
  · exact FrInverse.encoded_canonical _
  · exact (FrInverse.encoded_canonical _).trans (by decide +kernel)

theorem reference_decoded (base exponent : ScalarBytes) :
    FrInverse.decode (referenceBytes base exponent) =
      Fr.powNat (FrInverse.decode base) (exponentValue exponent) := by
  unfold referenceBytes
  let value := Fr.powNat (FrInverse.decode base) (exponentValue exponent)
  change FrInverse.decode (FrInverse.encode value) = value
  rw [FrInverse.decode, FrInverse.encode, ofLE_toLE,
    Nat.mod_eq_of_lt ((FrInverse.encoded_canonical value).trans (by decide +kernel : modulus < 256 ^ 32))]
  exact FrInverse.decode_encodeValue value

end Crypto.Kzg.FrPow
