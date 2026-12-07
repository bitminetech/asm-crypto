import Proofs.BlsFp2Sqrt.Formula
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp2Sqrt

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (toFp fromFp fromFp2)
open Crypto.BlsFpSqrt (fromFp_injective fromFp_canonical from_toFp)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Base.ByteOrder (ofLE)

theorem roundtrip (a : Fp) : toFp (fromFp a) = a :=
  fromFp_injective (from_toFp _ (fromFp_canonical a))

theorem add_value (a b : Fp) : (fromFp a + fromFp b) % modulus = fromFp (a + b) := by
  exact (congrArg Prod.fst (BlsFp6Mul.fp2_add ⟨a, 0⟩ ⟨b, 0⟩)).symm

theorem mul_value (a b : Fp) : referenceValue (fromFp a) (fromFp b) = fromFp (a * b) := by
  have same := congrArg Prod.fst (BlsFp6Mul.fp2_mul ⟨a, 0⟩ ⟨b, 0⟩)
  change fromFp (a * b - (0 : Fp) * 0) =
    BlsFp2Mul.subtract (referenceValue (fromFp a) (fromFp b))
      (referenceValue (fromFp (0 : Fp)) (fromFp (0 : Fp))) at same
  rw [mul_zero, sub_zero, show fromFp (0 : Fp) = 0 by decide +kernel] at same
  simpa [referenceValue, BlsFp2Mul.subtract,
    Nat.mod_eq_of_lt (BlsFp2Mul.multiply_bound (fromFp a) (fromFp b))] using same.symm

theorem zero_value (a : Fp) : fromFp a = 0 ↔ a.isZero = true := by
  rw [Fp.isZero_iff]
  have zero : fromFp (0 : Fp) = 0 := by decide +kernel
  exact ⟨fun equal => fromFp_injective (equal.trans zero.symm),
    fun equal => (congrArg fromFp equal).trans zero⟩

theorem equal_value (a b : Fp) : fromFp a = fromFp b ↔ a.beq b = true := by
  rw [Fp.beq_iff]
  exact fromFp_injective.eq_iff

theorem encode_schedule (input : BlsFp2Add.Element) :
    (fixedSchedule (BlsFp6Mul.toFp2 (ofLE input.c0, ofLE input.c1))).map fromFp2 =
      reference input := by
  rw [fixedSchedule_eq]
  rfl

end Crypto.BlsFp2Sqrt
