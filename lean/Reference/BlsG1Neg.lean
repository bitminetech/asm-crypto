import Reference.BlsFpNeg

namespace Crypto.BlsG1Neg

open EthLib.Base.ByteOrder (ofLE)

abbrev FieldElement := Crypto.BlsFpNeg.FieldElement

/-- The three 48-byte Montgomery coordinates in the public G1 memory layout. -/
structure Point where
  x : FieldElement
  y : FieldElement
  z : FieldElement

def Valid (p : Point) : Prop :=
  Crypto.BlsFpNeg.Valid p.x ∧ Crypto.BlsFpNeg.Valid p.y ∧ Crypto.BlsFpNeg.Valid p.z

/-- The independent coordinate result of negating a Jacobian G1 point. -/
def reference (p : Point) : FieldElement × Nat × FieldElement :=
  (p.x, Crypto.BlsFpNeg.reference p.y, p.z)

def Result (input output : Point) : Prop :=
  (output.x, ofLE output.y, output.z) = reference input

theorem result_of_coordinates {input output : Point}
    (x : output.x = input.x) (y : Crypto.BlsFpNeg.Result input.y output.y)
    (z : output.z = input.z) : Result input output := by
  unfold Result reference
  rw [x, z]
  exact congrArg (fun value => (input.x, value, input.z)) y

theorem output_canonical {input output : Point} (valid : Valid input) (result : Result input output) :
    Valid output := by
  have x := congrArg Prod.fst result
  have y := congrArg (fun p : FieldElement × Nat × FieldElement => p.2.1) result
  have z := congrArg (fun p : FieldElement × Nat × FieldElement => p.2.2) result
  change output.x = input.x at x
  change ofLE output.y = Crypto.BlsFpNeg.reference input.y at y
  change output.z = input.z at z
  exact ⟨by rw [x]; exact valid.1,
    by simp only [Crypto.BlsFpNeg.Valid, y]; exact Crypto.BlsFpNeg.reference_canonical input.y,
    by rw [z]; exact valid.2.2⟩

end Crypto.BlsG1Neg
