import Reference.BlsG1Add

namespace Crypto.BlsG1AddSelect

open Crypto.BlsG1Neg (Point)
open Crypto.BlsG1Double (coordinates)
open EthLib.Cryptography.Bls (G1 Fp)

/-- The selector writes the pinned Jacobian sum and the canonical infinity scratch point. -/
def reference (first second : Point) : (Nat × Nat × Nat) × (Nat × Nat × Nat) :=
  (BlsG1Add.reference first second, coordinates (G1.zero : G1 Fp))

end Crypto.BlsG1AddSelect
