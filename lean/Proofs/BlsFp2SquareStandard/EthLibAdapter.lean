import Reference.BlsFp2SquareStandard
import Proofs.BlsFp6Mul.EthLibAdapter
import Proofs.BlsFp2MulFpStandard.EthLibAdapter

namespace Crypto.BlsFp2SquareStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp2 fromFp_toFp toFp2 fp2_mul)
open EthLib.Base.ByteOrder (ofLE)

theorem ethlib_agreement (a : Element) (real : ofLE a.c0 < modulus)
    (imaginary : ofLE a.c1 < modulus) :
    ethlibReference a = Crypto.BlsFp2Square.reference a := by
  let words := (ofLE a.c0, ofLE a.c1)
  have wa : fromFp2 (toFp2 words) = words :=
    Prod.ext ((fromFp_toFp _).trans (Nat.mod_eq_of_lt real))
      ((fromFp_toFp _).trans (Nat.mod_eq_of_lt imaginary))
  change fromFp2 (toFp2 words * toFp2 words) = _
  rw [fp2_mul, wa]
  unfold Crypto.BlsFp6Mul.product Crypto.BlsFp2Square.reference
  dsimp [words]
  rw [Nat.two_mul]
  have comm (x y : Nat) : Crypto.BlsFpMul.referenceValue y x = Crypto.BlsFpMul.referenceValue x y := by
    unfold Crypto.BlsFpMul.referenceValue
    rw [Nat.mul_comm y x]
  rw [comm (ofLE a.c0) (ofLE a.c1)]

theorem canonical_ethlib (a : Element) : (ethlibReference a).1 < modulus ∧ (ethlibReference a).2 < modulus := by
  let x := toFp2 (ofLE a.c0, ofLE a.c1)
  exact ⟨(x * x).c0.lt, (x * x).c1.lt⟩

open Crypto.BlsFp2MulFpStandard (decode decodeCoefficient decoded_product)

def squareDecoded (a : ZMod modulus × ZMod modulus) : ZMod modulus × ZMod modulus :=
  (a.1 * a.1 - a.2 * a.2, 2 * a.1 * a.2)

set_option maxRecDepth 10000 in
theorem decoded_ethlib (a : Element) (real : ofLE a.c0 < modulus) (imaginary : ofLE a.c1 < modulus) :
    decode (ethlibReference a) = squareDecoded (decode (ofLE a.c0, ofLE a.c1)) := by
  rw [ethlib_agreement a real imaginary]
  unfold Crypto.BlsFp2Square.reference decode squareDecoded
  apply Prod.ext
  · let x := Crypto.BlsFpMul.referenceValue (ofLE a.c0) (ofLE a.c0)
    let y := Crypto.BlsFpMul.referenceValue (ofLE a.c1) (ofLE a.c1)
    change decodeCoefficient ((x + modulus - y) % modulus) = _
    have fits : y < modulus := Crypto.BlsFp2Mul.multiply_bound _ _
    have diff : y ≤ x + modulus := by omega
    have sub : decodeCoefficient ((x + modulus - y) % modulus) =
        decodeCoefficient x - decodeCoefficient y := by
      simp only [decodeCoefficient, ZMod.natCast_mod, Nat.cast_sub diff, Nat.cast_add, ZMod.natCast_self, add_zero]
      ring
    rw [sub, decoded_product, decoded_product]
  · change decodeCoefficient ((2 * Crypto.BlsFpMul.referenceValue (ofLE a.c0) (ofLE a.c1)) % modulus) = _
    have scale (n : Nat) : decodeCoefficient ((2*n) % modulus) = 2 * decodeCoefficient n := by
      simp only [decodeCoefficient, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [scale, decoded_product]
    ring

#print axioms ethlib_agreement

end Crypto.BlsFp2SquareStandard
