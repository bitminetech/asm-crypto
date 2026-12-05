import Reference.BlsFp2Add
import Reference.BlsFpMul

namespace Crypto.BlsFp2Mul

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open EthLib.Base.ByteOrder (ofLE)

/-- Direct coefficient multiplication in the quadratic extension u² = -1.
    Each coefficient product uses one Montgomery scaling. -/
def reference (a b : Element) : Nat × Nat :=
  let a0 := ofLE a.c0
  let a1 := ofLE a.c1
  let b0 := ofLE b.c0
  let b1 := ofLE b.c1
  ((referenceValue a0 b0 + modulus - referenceValue a1 b1) % modulus,
   (referenceValue a0 b1 + referenceValue a1 b0) % modulus)

end Crypto.BlsFp2Mul
