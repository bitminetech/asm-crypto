import Reference.BlsFpAdd

namespace Crypto.BlsFp2Add

open Crypto.BlsFpNeg (FieldElement)

/-- A quadratic-extension element carries the constant coefficient first. -/
structure Element where
  c0 : FieldElement
  c1 : FieldElement

/-- Coefficientwise addition on canonical Montgomery representatives. -/
def reference (a b : Element) : Nat × Nat :=
  (Crypto.BlsFpAdd.reference a.c0 b.c0, Crypto.BlsFpAdd.reference a.c1 b.c1)

end Crypto.BlsFp2Add
