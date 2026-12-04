import Reference.BlsFp2Add
import Reference.BlsFpSub

namespace Crypto.BlsFp2Sub

open Crypto.BlsFp2Add (Element)

/-- Coefficientwise subtraction on canonical Montgomery representatives. -/
def reference (a b : Element) : Nat × Nat :=
  (Crypto.BlsFpSub.reference a.c0 b.c0, Crypto.BlsFpSub.reference a.c1 b.c1)

end Crypto.BlsFp2Sub
