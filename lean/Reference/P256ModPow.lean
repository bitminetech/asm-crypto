import Reference.P256ModMul

namespace Crypto.P256.ModPow

open Crypto.P256.ModMul (NumberBytes radix)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- Decode the Montgomery input with the inverse of the radix. -/
def decodeMont (m value : Nat) : Nat := Crypto.P256.ModMul.referenceValue m value 1

/-- Represent an ordinary number in Montgomery form for the caller's modulus. -/
def encodeMont (m value : Nat) : Nat := value * radix % m

def referenceValue (m base exponent : Nat) : Nat :=
  encodeMont m (decodeMont m base ^ exponent)

def referenceBytes (m base exponent : NumberBytes) : NumberBytes :=
  toLE 32 (referenceValue (ofLE m) (ofLE base) (ofLE exponent))

end Crypto.P256.ModPow
