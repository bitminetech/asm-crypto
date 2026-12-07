import Reference.BlsG2Affine
import EthLib.Cryptography.Bls.HashToCurve

namespace Crypto.BlsPsi2

open Crypto.BlsG2Neg (Point)
open Crypto.BlsFp6Mul (fromFp2)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Bls.HashToCurve (psi2)

abbrev Coordinate := Nat × Nat
abbrev Coordinates := Coordinate × Coordinate × Coordinate

def encode (point : G2) : Coordinates :=
  (fromFp2 point.x, fromFp2 point.y, fromFp2 point.z)

/-- Apply the pinned EthLib endomorphism to the decoded native Montgomery point. -/
def reference (point : Point) : Coordinates :=
  encode (psi2 (Crypto.BlsG2Affine.decode point))

end Crypto.BlsPsi2
