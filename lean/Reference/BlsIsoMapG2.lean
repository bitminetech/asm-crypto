import Reference.BlsFp6Inverse
import EthLib.Cryptography.Bls.HashToCurve

namespace Crypto.BlsIsoMapG2

open Crypto.BlsFp6Mul (fromFp2 toFp2)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Bls.HashToCurve (isoMapG2)

def coordinates (p : G2) : Crypto.BlsFp6Neg.Value :=
  (fromFp2 p.x, fromFp2 p.y, fromFp2 p.z)

/-- The RFC 9380 E.3 map on the two supplied Montgomery coefficients. -/
def referenceValue (x y : Nat × Nat) : Crypto.BlsFp6Neg.Value :=
  coordinates (isoMapG2 (toFp2 x) (toFp2 y))

end Crypto.BlsIsoMapG2
