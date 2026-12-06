import Reference.BlsG1Double

namespace Crypto.BlsG1AddAffine

open Crypto.BlsG1Neg (FieldElement Point)
open Crypto.BlsG1Double (coordinates decode)
open Crypto.BlsFp6Mul (toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)

/-- The native affine input contains two canonical 48-byte Montgomery coordinates. -/
structure AffinePoint where
  x : FieldElement
  y : FieldElement

def decodeAffine (point : AffinePoint) : G1 Fp :=
  ⟨toFp (ofLE point.x), toFp (ofLE point.y), FieldOps.one⟩

/-- The pinned Jacobian sum with an affine second point, in native Montgomery form. -/
def reference (point : Point) (xy : AffinePoint) : Nat × Nat × Nat :=
  coordinates (G1.add (decode point) (decodeAffine xy))

end Crypto.BlsG1AddAffine
