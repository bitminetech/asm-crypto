import Reference.BlsFp2Neg

namespace Crypto.BlsFp6Neg

abbrev Fp2 := Crypto.BlsFp2Add.Element

structure Element where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2

abbrev Value := (Nat × Nat) × (Nat × Nat) × (Nat × Nat)

/-- Negation in Fp6 negates each of the three Fp2 coefficients. -/
def reference (a : Element) : Value :=
  (Crypto.BlsFp2Neg.reference a.c0, Crypto.BlsFp2Neg.reference a.c1,
    Crypto.BlsFp2Neg.reference a.c2)

end Crypto.BlsFp6Neg
