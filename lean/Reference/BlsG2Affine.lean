import Reference.BlsG2Neg
import Reference.BlsFp6MulEthLib
import EthLib.Cryptography.Bls.G2

namespace Crypto.BlsG2Affine

open Crypto.BlsG2Neg (Point)
open Crypto.BlsFp6Mul (toFp2 fromFp2)
open Crypto.BlsFp6MulV (representative)
open EthLib.Cryptography.Bls (G2)

abbrev Coordinate := Nat × Nat
abbrev Affine := Coordinate × Coordinate

/-- Decode the native Jacobian point to the pinned EthLib representation. -/
def decode (p : Point) : G2 :=
  ⟨toFp2 (representative p.x), toFp2 (representative p.y), toFp2 (representative p.z)⟩

/-- Project the point to its two canonical Montgomery affine coordinates. -/
def reference (p : Point) : Affine :=
  let (x, y) := (decode p).toAffine
  (fromFp2 x, fromFp2 y)

end Crypto.BlsG2Affine
