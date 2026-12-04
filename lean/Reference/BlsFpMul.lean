import Reference.BlsFpNeg

namespace Crypto.BlsFpMul

open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- The inverse of 2^384 modulo the BLS12-381 base-field modulus. -/
def radixInverse : Nat := 0x14fec701e8fb0ce9ed5e64273c4f538b1797ab1458a88de9343ea97914956dc87fe11274d898fafbf4d38259380b4820

/-- Montgomery multiplication of one 384-bit integer and one canonical residue. -/
def referenceValue (a b : Nat) : Nat := a * b * radixInverse % modulus

def referenceBytes (a b : FieldElement) : FieldElement := toLE 48 (referenceValue (ofLE a) (ofLE b))

end Crypto.BlsFpMul
