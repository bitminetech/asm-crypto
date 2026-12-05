import Reference.BlsFp2Add
import Reference.BlsFpMul

namespace Crypto.BlsFp2MulFp

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpMul (referenceValue)
open EthLib.Base.ByteOrder (ofLE)

/-- Scalar multiplication in the quadratic extension, with all values in Montgomery form. -/
def reference (a : Element) (scalar : FieldElement) : Nat × Nat :=
  let k := ofLE scalar
  (referenceValue (ofLE a.c0) k, referenceValue (ofLE a.c1) k)

end Crypto.BlsFp2MulFp
