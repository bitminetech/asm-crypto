import Reference.BlsFp2Add
import Reference.BlsFpSub

namespace Crypto.BlsFp2MulNr

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

/-- Multiplication by 1 + u in the quadratic extension with u² = -1.
The input and output coefficients are canonical Montgomery representatives. -/
def reference (a : Element) : Nat × Nat :=
  let a₀ := ofLE a.c0
  let a₁ := ofLE a.c1
  ((a₀ + modulus - a₁) % modulus, (a₀ + a₁) % modulus)

end Crypto.BlsFp2MulNr
