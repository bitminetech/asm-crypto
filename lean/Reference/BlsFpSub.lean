import Reference.BlsFpNeg

namespace Crypto.BlsFpSub

open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)

/-- Subtraction of canonical BLS12-381 Montgomery representatives. -/
def reference (a b : FieldElement) : Nat :=
  (ofLE a + modulus - ofLE b) % modulus

end Crypto.BlsFpSub
