import Reference.BlsFp2Add
import Reference.BlsFpMul

namespace Crypto.BlsFp2Square

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open EthLib.Base.ByteOrder (ofLE)

/-- Square in the quadratic extension with u² = -1 and Montgomery coefficients. -/
def reference (a : Element) : Nat × Nat :=
  let x := ofLE a.c0
  let y := ofLE a.c1
  ((referenceValue x x + modulus - referenceValue y y) % modulus,
    (2 * referenceValue x y) % modulus)

end Crypto.BlsFp2Square
