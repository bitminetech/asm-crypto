import Reference.KzgBatchInverse
import Reference.KzgDomain
import EthLib.Cryptography.Kzg.Core

namespace Crypto.Kzg.QuotientInDomain

open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open EthLib.Cryptography.Kzg (computeQuotientEvalWithinDomain)

/-- Each argument and the result use the unsigned value of a 32-byte
    little-endian Montgomery residue. The polynomial is in domain order. -/
def reference (z : Nat) (poly : List Nat) (y : Nat) : Nat :=
  encodeValue (computeQuotientEvalWithinDomain (decodeValue z)
    (poly.map decodeValue).toArray (decodeValue y))

end Crypto.Kzg.QuotientInDomain
