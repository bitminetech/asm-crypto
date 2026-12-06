import Reference.BlsG1Double

namespace Crypto.BlsG1Add

open Crypto.BlsG1Neg (Point)
open Crypto.BlsG1Double (coordinates decode)
open EthLib.Cryptography.Bls (G1)

/-- The pinned Jacobian sum, returned in canonical Montgomery coordinates. -/
def reference (first second : Point) : Nat × Nat × Nat :=
  coordinates (G1.add (decode first) (decode second))

end Crypto.BlsG1Add
