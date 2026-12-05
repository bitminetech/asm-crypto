import Reference.KzgFrInverse

namespace Crypto.Kzg.FrInverse

open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrMul (radixInverse referenceValue)
open EthLib.Cryptography.Bls (Fr)

private theorem product_one : radix * radixInverse ≡ 1 [MOD modulus] := by
  change radix * radixInverse % modulus = 1 % modulus
  rw [radix_inverse]
  rfl

theorem decode_encodeValue (a : Fr) : decodeValue (encodeValue a) = a := by
  apply Fr.val_injective
  rw [decodeValue, Fr.val_ofNat, modulus_agrees, Nat.mod_mod]
  have words : encodeValue a ≡ a.val * radix [MOD modulus] := Nat.mod_modEq _ _
  have neutral : a.val * (radix * radixInverse) ≡ a.val [MOD modulus] := by
    simpa only [Nat.mul_one] using product_one.mul_left a.val
  have reduce : encodeValue a * radixInverse ≡ a.val [MOD modulus] :=
    (words.mul_right radixInverse).trans (by simpa only [Nat.mul_assoc] using neutral)
  change (encodeValue a * radixInverse) % modulus = a.val % modulus at reduce
  rw [reduce, Nat.mod_eq_of_lt (modulus_agrees ▸ Fr.val_lt a)]

theorem encode_decodeValue (w : Nat) (valid : w < modulus) : encodeValue (decodeValue w) = w := by
  unfold encodeValue decodeValue
  rw [Fr.val_ofNat, modulus_agrees, Nat.mod_mod]
  have words : (w * radixInverse) % modulus ≡ w * radixInverse [MOD modulus] := Nat.mod_modEq _ _
  have neutral : w * (radixInverse * radix) ≡ w [MOD modulus] := by
    simpa only [Nat.mul_one, Nat.mul_comm radixInverse radix] using product_one.mul_left w
  have reduce : (w * radixInverse) % modulus * radix ≡ w [MOD modulus] :=
    (words.mul_right radix).trans (by simpa only [Nat.mul_assoc] using neutral)
  change ((w * radixInverse % modulus) * radix) % modulus = w % modulus at reduce
  rw [reduce, Nat.mod_eq_of_lt valid]

theorem encode_one : encodeValue Fr.one = radix % modulus := by
  rw [encodeValue, Fr.one_eq_one, Fr.val_one, Nat.one_mul]

theorem encode_mul (a b : Fr) :
    referenceValue (encodeValue a) (encodeValue b) = encodeValue (a * b) := by
  have left : encodeValue a ≡ a.val * radix [MOD modulus] := Nat.mod_modEq _ _
  have right : encodeValue b ≡ b.val * radix [MOD modulus] := Nat.mod_modEq _ _
  have input := (left.mul right).mul_right radixInverse
  have shape : (a.val * radix) * (b.val * radix) * radixInverse =
      (a.val * b.val * radix) * (radix * radixInverse) := by ring
  rw [shape] at input
  have simplify : (a.val * b.val * radix) * (radix * radixInverse) ≡ a.val * b.val * radix [MOD modulus] := by
    simpa only [Nat.mul_one] using product_one.mul_left (a.val * b.val * radix)
  have dst : (a.val * b.val % modulus) * radix ≡ a.val * b.val * radix [MOD modulus] :=
    (Nat.mod_modEq _ _).mul_right radix
  have agree := input.trans (simplify.trans dst.symm)
  simpa only [referenceValue, encodeValue, Fr.val_mul, modulus_agrees] using agree

theorem encoded_canonical (a : Fr) : encodeValue a < modulus :=
  Nat.mod_lt _ (by decide)

end Crypto.Kzg.FrInverse
