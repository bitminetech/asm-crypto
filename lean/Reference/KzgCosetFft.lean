import Reference.KzgFrInverse
import EthLib.Cryptography.Kzg.Fft

namespace Crypto.Kzg.CosetFft
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open EthLib.Cryptography.Kzg (cosetFftField)

/-- Decode the two arrays, apply the pinned coset transform, then encode the result.
    The inverse direction uses the same root table as the forward direction. -/
def reference (values roots : List Nat) (inverse : Bool) : List Nat :=
  (cosetFftField (values.map decodeValue).toArray (roots.map decodeValue).toArray inverse).toList.map encodeValue

end Crypto.Kzg.CosetFft
