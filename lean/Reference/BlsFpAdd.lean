import Reference.BlsFpNeg

namespace Crypto.BlsFpAdd

open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)

/-- Canonical Montgomery representatives add directly in the residue field. -/
def reference (a b : FieldElement) : Nat :=
  (ofLE a + ofLE b) % modulus

end Crypto.BlsFpAdd
