import Reference.KzgFrMul

namespace Crypto.Kzg.FrCanonical

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrMul (radixInverse)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- Convert a little-endian Montgomery representative to its scalar value. -/
def referenceBytes (a : ScalarBytes) : ScalarBytes :=
  toLE 32 (ofLE a * radixInverse % modulus)

theorem multiply_one (a : ScalarBytes) :
    Crypto.Kzg.FrMul.referenceBytes a (toLE 32 1) = referenceBytes a := by
  simp [Crypto.Kzg.FrMul.referenceBytes, Crypto.Kzg.FrMul.referenceValue, referenceBytes,
    EthLib.Base.ByteOrder.ofLE_toLE]

end Crypto.Kzg.FrCanonical
