import EthLib.Base.Proofs.ByteOrder
import Mathlib.Data.Int.GCD

namespace Crypto.P256.ModMul

open EthLib.Base.ByteOrder (ofLE toLE)

abbrev NumberBytes := Vector UInt8 32
abbrev wordRadix : Nat := 2 ^ 64
abbrev radix : Nat := wordRadix ^ 4

/-- Decodes the caller's modulus and multiplies by the inverse of the Montgomery radix. -/
def referenceValue (m a b : Nat) : Nat :=
  (((a : Int) * (b : Int) * radix.gcdA m) % (m : Int)).toNat

def referenceBytes (m a b : NumberBytes) : NumberBytes :=
  toLE 32 (referenceValue (ofLE m) (ofLE a) (ofLE b))

end Crypto.P256.ModMul
