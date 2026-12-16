import Reference.KzgFrInverse
import EthLib.Cryptography.Kzg.Fft

namespace Crypto.Kzg.Fft
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open EthLib.Cryptography.Kzg (fftField)

/-- Field values are canonical Montgomery residues in increasing address order.
    The inverse direction uses the same root table as the forward direction. -/
def reference (values roots : List Nat) (inverse : Bool) : List Nat :=
  (fftField (values.map decodeValue).toArray (roots.map decodeValue).toArray inverse).toList.map encodeValue

end Crypto.Kzg.Fft
