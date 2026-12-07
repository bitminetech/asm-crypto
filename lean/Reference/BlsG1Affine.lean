import Reference.BlsG1Neg
import Reference.BlsFp6MulEthLib
import EthLib.Cryptography.Bls.G1

namespace Crypto.BlsG1Affine

open Crypto.BlsG1Neg (Point)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp G1)

abbrev Affine := Nat × Nat

/-- Decode the native Jacobian coordinates as EthLib Montgomery field elements. -/
def decode (p : Point) : G1 Fp :=
  ⟨toFp (ofLE p.x), toFp (ofLE p.y), toFp (ofLE p.z)⟩

/-- Return the canonical Montgomery representatives of the affine coordinates. -/
def reference (p : Point) : Affine :=
  let (x, y) := (decode p).toAffine
  (fromFp x, fromFp y)

end Crypto.BlsG1Affine
