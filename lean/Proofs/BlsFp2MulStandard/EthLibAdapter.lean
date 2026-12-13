import Reference.BlsFp2MulStandard
import Proofs.BlsFp6Mul.EthLibAdapter
import Proofs.BlsFp2MulFpStandard.EthLibAdapter

namespace Crypto.BlsFp2MulStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp2 fromFp_toFp toFp2 fp2_mul)
open EthLib.Base.ByteOrder (ofLE)

theorem ethlib_agreement (a b : Element)
    (a0 : ofLE a.c0 < modulus) (a1 : ofLE a.c1 < modulus)
    (b0 : ofLE b.c0 < modulus) (b1 : ofLE b.c1 < modulus) :
    ethlibReference a b = Crypto.BlsFp2Mul.reference a b := by
  have reduced (x : Element) (x0 : ofLE x.c0 < modulus) (x1 : ofLE x.c1 < modulus) :
      fromFp2 (toFp2 (ofLE x.c0, ofLE x.c1)) = (ofLE x.c0, ofLE x.c1) :=
    Prod.ext ((fromFp_toFp _).trans (Nat.mod_eq_of_lt x0))
      ((fromFp_toFp _).trans (Nat.mod_eq_of_lt x1))
  change fromFp2 (toFp2 (ofLE a.c0, ofLE a.c1) * toFp2 (ofLE b.c0, ofLE b.c1)) = _
  rw [fp2_mul, reduced a a0 a1, reduced b b0 b1]
  rfl

theorem canonical_ethlib (a b : Element) :
    (ethlibReference a b).1 < modulus ∧ (ethlibReference a b).2 < modulus := by
  let result := EthLib.Cryptography.Fp2.mul
    (toFp2 (ofLE a.c0, ofLE a.c1)) (toFp2 (ofLE b.c0, ofLE b.c1))
  exact ⟨result.c0.lt, result.c1.lt⟩

open Crypto.BlsFp2MulFpStandard (decode decodeCoefficient decoded_product)

def multiplyDecoded (a b : ZMod modulus × ZMod modulus) : ZMod modulus × ZMod modulus :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

set_option maxRecDepth 10000 in
theorem decoded_ethlib (a b : Element)
    (a0 : ofLE a.c0 < modulus) (a1 : ofLE a.c1 < modulus)
    (b0 : ofLE b.c0 < modulus) (b1 : ofLE b.c1 < modulus) :
    decode (ethlibReference a b) =
      multiplyDecoded (decode (ofLE a.c0, ofLE a.c1)) (decode (ofLE b.c0, ofLE b.c1)) := by
  rw [ethlib_agreement a b a0 a1 b0 b1]
  unfold Crypto.BlsFp2Mul.reference decode multiplyDecoded
  apply Prod.ext
  · let x := Crypto.BlsFpMul.referenceValue (ofLE a.c0) (ofLE b.c0)
    let y := Crypto.BlsFpMul.referenceValue (ofLE a.c1) (ofLE b.c1)
    change decodeCoefficient ((x + modulus - y) % modulus) = _
    have fits : y < modulus := Crypto.BlsFp2Mul.multiply_bound _ _
    have diff : y ≤ x + modulus := by omega
    have sub : decodeCoefficient ((x + modulus - y) % modulus) =
        decodeCoefficient x - decodeCoefficient y := by
      simp only [decodeCoefficient, ZMod.natCast_mod, Nat.cast_sub diff, Nat.cast_add, ZMod.natCast_self, add_zero]
      ring
    rw [sub, decoded_product, decoded_product]
  · let x := Crypto.BlsFpMul.referenceValue (ofLE a.c0) (ofLE b.c1)
    let y := Crypto.BlsFpMul.referenceValue (ofLE a.c1) (ofLE b.c0)
    change decodeCoefficient ((x + y) % modulus) = _
    have sum : decodeCoefficient ((x + y) % modulus) = decodeCoefficient x + decodeCoefficient y := by
      simp only [decodeCoefficient, ZMod.natCast_mod, Nat.cast_add]
      ring
    rw [sum, decoded_product, decoded_product]

#print axioms ethlib_agreement
#print axioms decoded_ethlib

end Crypto.BlsFp2MulStandard
