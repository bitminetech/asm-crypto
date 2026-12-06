import Reference.BlsG2Neg
import Reference.BlsFp6MulEthLib
import EthLib.Cryptography.Bls.G2

namespace Crypto.BlsG2Double

open Crypto.BlsG2Neg (Point)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (toFp2 fromFp2)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (G1 G2)

abbrev Pair := Nat × Nat
abbrev Coordinates := Pair × Pair × Pair

def representative (a : Element) : Pair := (ofLE a.c0, ofLE a.c1)

def decode (point : Point) : G2 :=
  ⟨toFp2 (representative point.x), toFp2 (representative point.y), toFp2 (representative point.z)⟩

def coordinates (p : G2) : Coordinates := (fromFp2 p.x, fromFp2 p.y, fromFp2 p.z)

/-- At the pinned EthLib revision G2 is G1 over Fp2, sharing its doubling operation. -/
def reference (p : Point) : Coordinates := coordinates (G1.double (decode p))

end Crypto.BlsG2Double
