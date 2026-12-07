import Reference.BlsPsi2

namespace Crypto.BlsPsi

open Crypto.BlsG2Neg (Point)
open Crypto.BlsPsi2 (Coordinates encode)
open EthLib.Cryptography.Bls.HashToCurve (psi)

/-- Apply the pinned EthLib endomorphism to the decoded native Montgomery point. -/
def reference (point : Point) : Coordinates :=
  encode (psi (Crypto.BlsG2Affine.decode point))

end Crypto.BlsPsi
