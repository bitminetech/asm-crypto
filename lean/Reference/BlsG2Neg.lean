import Reference.BlsFp2Neg

namespace Crypto.BlsG2Neg

open EthLib.Base.ByteOrder (ofLE)
open Crypto.BlsFp2Add (Element)

/-- The three 96-byte quadratic-extension coordinates in the documented
    G2 memory layout, with the constant coefficient first in each coordinate. -/
structure Point where
  x : Element
  y : Element
  z : Element

def ValidCoordinate (a : Element) : Prop :=
  Crypto.BlsFpNeg.Valid a.c0 ∧ Crypto.BlsFpNeg.Valid a.c1

def Valid (p : Point) : Prop :=
  ValidCoordinate p.x ∧ ValidCoordinate p.y ∧ ValidCoordinate p.z

/-- On Jacobian coordinates, negation preserves X and Z and negates Y. -/
def reference (p : Point) : Element × (Nat × Nat) × Element :=
  (p.x, Crypto.BlsFp2Neg.reference p.y, p.z)

def Result (input output : Point) : Prop :=
  (output.x, (ofLE output.y.c0, ofLE output.y.c1), output.z) = reference input

theorem result_of_coordinates {input output : Point}
    (x : output.x = input.x)
    (y : (ofLE output.y.c0, ofLE output.y.c1) = Crypto.BlsFp2Neg.reference input.y)
    (z : output.z = input.z) : Result input output := by
  unfold Result reference
  rw [x, y, z]

theorem output_canonical {input output : Point} (valid : Valid input) (result : Result input output) :
    Valid output := by
  have x := congrArg Prod.fst result
  have y0 := congrArg (fun p : Element × (Nat × Nat) × Element => p.2.1.1) result
  have y1 := congrArg (fun p : Element × (Nat × Nat) × Element => p.2.1.2) result
  have z := congrArg (fun p : Element × (Nat × Nat) × Element => p.2.2) result
  change output.x = input.x at x
  change ofLE output.y.c0 = Crypto.BlsFpNeg.reference input.y.c0 at y0
  change ofLE output.y.c1 = Crypto.BlsFpNeg.reference input.y.c1 at y1
  change output.z = input.z at z
  refine ⟨by rw [x]; exact valid.1, ⟨?_, ?_⟩, by rw [z]; exact valid.2.2⟩
  · simpa only [Crypto.BlsFpNeg.Valid, y0] using Crypto.BlsFpNeg.reference_canonical input.y.c0
  · simpa only [Crypto.BlsFpNeg.Valid, y1] using Crypto.BlsFpNeg.reference_canonical input.y.c1

end Crypto.BlsG2Neg
