import Reference.BlsFp2MulNr
import Reference.BlsFp6Neg

namespace Crypto.BlsFp6MulV

open Crypto.BlsFp6Neg (Element Value)
open EthLib.Base.ByteOrder (ofLE)

def representative (a : Crypto.BlsFp2Add.Element) : Nat × Nat :=
  (ofLE a.c0, ofLE a.c1)

/-- Multiplication by the cubic generator with v³ = 1 + u. -/
def reference (a : Element) : Value :=
  (Crypto.BlsFp2MulNr.reference a.c2, representative a.c0, representative a.c1)

end Crypto.BlsFp6MulV
