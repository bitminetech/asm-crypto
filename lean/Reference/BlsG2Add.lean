import Reference.BlsG2Double

namespace Crypto.BlsG2Add

open Crypto.BlsG2Neg (Point)
open Crypto.BlsG2Double (Coordinates coordinates decode)
open EthLib.Cryptography.Bls (G1)

/-- Jacobian sum over the BLS12-381 twist, in the native Montgomery layout. -/
def reference (first second : Point) : Coordinates :=
  coordinates (G1.add (decode first) (decode second))

end Crypto.BlsG2Add
