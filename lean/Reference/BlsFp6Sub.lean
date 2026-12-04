import Reference.BlsFp2Sub

namespace Crypto.BlsFp6Sub

abbrev Fp2 := Crypto.BlsFp2Add.Element

structure Element where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2

abbrev Value := (Nat × Nat) × (Nat × Nat) × (Nat × Nat)

/-- Subtraction in Fp6 is coefficientwise subtraction of the three Fp2 terms. -/
def reference (a b : Element) : Value :=
  (Crypto.BlsFp2Sub.reference a.c0 b.c0, Crypto.BlsFp2Sub.reference a.c1 b.c1,
    Crypto.BlsFp2Sub.reference a.c2 b.c2)

end Crypto.BlsFp6Sub
