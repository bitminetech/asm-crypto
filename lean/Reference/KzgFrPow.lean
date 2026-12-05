import Reference.KzgFrInverse

namespace Crypto.Kzg.FrPow

open Crypto.Kzg.FrSub (ScalarBytes)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fr)

/-- The four little-endian exponent limbs are an unsigned public integer. -/
def exponentValue (bytes : ScalarBytes) : Nat := ofLE bytes

/-- Use the same little-endian Montgomery representation for the input and output. -/
def referenceBytes (base exponent : ScalarBytes) : ScalarBytes :=
  FrInverse.encode (Fr.powNat (FrInverse.decode base) (exponentValue exponent))

end Crypto.Kzg.FrPow
