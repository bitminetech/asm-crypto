import Reference.BlsFp2Add
import Reference.BlsFpNeg

namespace Crypto.BlsFp2Neg

open Crypto.BlsFp2Add (Element)

/-- Negate each canonical Montgomery representative independently. -/
def reference (a : Element) : Nat × Nat :=
  (Crypto.BlsFpNeg.reference a.c0, Crypto.BlsFpNeg.reference a.c1)

end Crypto.BlsFp2Neg
