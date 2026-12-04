import Reference.BlsFp2Add

namespace Crypto.BlsFp6Add

abbrev Fp2 := Crypto.BlsFp2Add.Element

structure Element where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2

abbrev Value := (Nat × Nat) × (Nat × Nat) × (Nat × Nat)

/-- Addition in Fp6 is coefficientwise addition of the three Fp2 terms. -/
def reference (a b : Element) : Value :=
  (Crypto.BlsFp2Add.reference a.c0 b.c0, Crypto.BlsFp2Add.reference a.c1 b.c1,
    Crypto.BlsFp2Add.reference a.c2 b.c2)

end Crypto.BlsFp6Add
