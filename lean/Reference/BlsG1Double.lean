import Reference.BlsG1Neg
import Reference.BlsFp6MulEthLib
import EthLib.Cryptography.Bls.G1

namespace Crypto.BlsG1Double

open Crypto.BlsG1Neg (Point)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp G1)

/-- Decode three canonical 48-byte Montgomery coordinates in Jacobian order. -/
def decode (point : Point) : G1 Fp :=
  ⟨toFp (ofLE point.x), toFp (ofLE point.y), toFp (ofLE point.z)⟩

/-- The canonical Montgomery coordinates returned by the pinned EthLib operation. -/
def coordinates (point : G1 Fp) : Nat × Nat × Nat :=
  (fromFp point.x, fromFp point.y, fromFp point.z)

def reference (point : Point) : Nat × Nat × Nat :=
  coordinates (G1.double (decode point))

end Crypto.BlsG1Double
