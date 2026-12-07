import Reference.BlsG1Affine
import Reference.BlsFpInverse
import Proofs.BlsFpPow.Storage

namespace Crypto.BlsG1Affine

open Crypto.BlsG1Neg (Point)
open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpPow (encoded_input encoded_product)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp G1)

abbrev multiply := Crypto.BlsFpMul.referenceValue

def inverse (value : Nat) : Nat := fromFp (toFp value).inverse

theorem inverse_reduced (value : Nat) : inverse value < modulus := (toFp value).inverse.lt

theorem multiply_reduced (a b : Nat) : multiply a b < modulus :=
  Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive

set_option exponentiation.threshold 384 in
theorem inverse_agrees (a : FieldElement) :
    ofLE (Crypto.BlsFpInverse.reference a) = inverse (ofLE a) := by
  unfold Crypto.BlsFpInverse.reference inverse
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (inverse_reduced _) (by decide : modulus < 256 ^ 48))

private theorem affine_formula (p : G1 Fp) :
    p.toAffine =
      let zi := p.z.inverse
      let zi2 := zi * zi
      let zi3 := zi2 * zi
      (p.x * zi2, p.y * zi3) := by
  change (if p.z.isZero then (0, 0) else _) = _
  by_cases infinity : p.z.isZero = true
  · have inverseZero : (0 : Fp).inverse = 0 :=
      Fp.toZMod.injective (by simp [Fp.toZMod_inverse])
    rw [if_pos infinity, Fp.isZero_iff.mp infinity, inverseZero]
    simp only [mul_zero]
  · rw [if_neg infinity]
    rfl

def plan (p : Point) : Affine :=
  let zi := inverse (ofLE p.z)
  let zi2 := multiply zi zi
  let zi3 := multiply zi2 zi
  (multiply (ofLE p.x) zi2, multiply (ofLE p.y) zi3)

theorem plan_eq_reference (p : Point) (valid : Crypto.BlsG1Neg.Valid p) : plan p = reference p := by
  rw [reference, affine_formula]
  simp only [plan, decode, encoded_product, encoded_input p.x valid.1, encoded_input p.y valid.2.1,
    inverse]

end Crypto.BlsG1Affine
