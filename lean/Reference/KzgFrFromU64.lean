import Reference.KzgFrMul
import Reference.KzgFrInverse
import Mathlib.Data.Nat.ModEq

namespace Crypto.Kzg.FrFromU64

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (toLE)

/-- Montgomery representation of the unsigned scalar in the input buffer. -/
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

open EthLib.Cryptography.Bls (Fr)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open Crypto.Kzg.FrInverse (decode decodeValue radix_inverse)

theorem reference_canonical (value : BitVec 64) : ofLE (referenceBytes value) < modulus := by
  have range : referenceValue value < modulus := Nat.mod_lt _ (by decide)
  rw [referenceBytes, ofLE_toLE, Nat.mod_eq_of_lt (range.trans (by decide : modulus < 256 ^ 32))]
  exact range

theorem decode_reference (value : BitVec 64) : decode (referenceBytes value) = Fr.ofNat value.toNat := by
  have range : referenceValue value < modulus := Nat.mod_lt _ (by decide)
  have encoded : ofLE (referenceBytes value) = referenceValue value := by
    rw [referenceBytes, ofLE_toLE, Nat.mod_eq_of_lt (range.trans (by decide : modulus < 256 ^ 32))]
  unfold decode decodeValue
  rw [encoded, referenceValue, Nat.mod_mul_mod, Nat.mul_assoc,
    Nat.mul_mod value.toNat, show 2 ^ 256 * Crypto.Kzg.FrMul.radixInverse % modulus = 1 from radix_inverse,
    Nat.mul_one, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt (input_canonical value)]

def PinnedResult (value : BitVec 64) (status : BitVec 64) (bytes : ScalarBytes) : Prop :=
  status = 0 ∧ ofLE bytes < modulus ∧ decode bytes = Fr.ofNat value.toNat

theorem pinned_result (value : BitVec 64) : PinnedResult value 0 (referenceBytes value) :=
  ⟨rfl, reference_canonical value, decode_reference value⟩

end Crypto.Kzg.FrFromU64
