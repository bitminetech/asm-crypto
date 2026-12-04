import Reference.KzgFrMul
import Mathlib.Data.Nat.ModEq

namespace Crypto.Kzg.FrFromU64

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (toLE)

/-- Montgomery representation of the unsigned scalar in the input register. -/
def referenceValue (value : BitVec 64) : Nat := value.toNat * 2 ^ 256 % modulus

def referenceBytes (value : BitVec 64) : ScalarBytes := toLE 32 (referenceValue value)

/-- The encoding multiplier stored after the modulus, inverse, and radix. -/
def radixSquared : Nat := 2 ^ 512 % modulus

theorem radix_squared_literal : radixSquared =
    0x0748d9d99f59ff1105d314967254398f2b6cedcb87925c23c999e990f3f29c6d := by
  decide +kernel

theorem radix_squared_canonical : radixSquared < modulus := by decide +kernel

theorem input_canonical (value : BitVec 64) : value.toNat < modulus :=
  Nat.lt_trans value.isLt (by decide +kernel)

theorem reference_mul (value : BitVec 64) :
    Crypto.Kzg.FrMul.referenceValue value.toNat radixSquared = referenceValue value := by
  have bridge : radixSquared * Crypto.Kzg.FrMul.radixInverse % modulus = 2 ^ 256 % modulus := by
    decide +kernel
  unfold Crypto.Kzg.FrMul.referenceValue referenceValue
  rw [Nat.mul_assoc, Nat.mul_mod value.toNat (radixSquared * Crypto.Kzg.FrMul.radixInverse), bridge,
    ← Nat.mul_mod]

end Crypto.Kzg.FrFromU64
