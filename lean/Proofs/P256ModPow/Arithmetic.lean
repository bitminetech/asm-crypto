import Reference.P256ModPow
import Proofs.P256ModMul.Montgomery

namespace Crypto.P256.ModPow

open Crypto.P256.ModMul (radix)

private theorem nat_reference (m a b : Nat) (positive : 0 < m) :
    (Crypto.P256.ModMul.referenceValue m a b : Int) =
      ((a : Int) * (b : Int) * radix.gcdA m) % m := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt positive)))

private theorem nat_encode (m x : Nat) :
    (encodeMont m x : Int) = ((x : Int) * (radix : Int)) % m := by
  simp only [encodeMont, Int.natCast_emod, Int.natCast_mul]

private theorem invert_radix (m : Nat) (coprime : Nat.Coprime radix m) :
    (radix : Int) * radix.gcdA m ≡ 1 [ZMOD m] := by
  have eq := Nat.gcd_eq_gcd_ab radix m
  rw [show Nat.gcd radix m = 1 from coprime] at eq
  have same : (radix : Int) * radix.gcdA m + (m : Int) * radix.gcdB m = (1 : Int) := by
    exact_mod_cast eq.symm
  apply Int.add_modulus_mul_modEq_iff.mp
  rw [same]

private theorem encode_mod (m value : Nat) :
    (encodeMont m value : Int) ≡ (value : Int) * radix [ZMOD m] := by
  rw [nat_encode]
  exact Int.mod_modEq _ _

theorem decode_encode (m value : Nat) (positive : 0 < m) (coprime : Nat.Coprime radix m)
    (bounded : value < m) : encodeMont m (decodeMont m value) = value := by
  unfold decodeMont
  have castValue := nat_reference m value 1 positive
  have raw : (Crypto.P256.ModMul.referenceValue m value 1 : Int) ≡ (value : Int) * radix.gcdA m [ZMOD m] := by
    rw [castValue, Int.natCast_one, Int.mul_one]
    exact Int.mod_modEq _ _
  have out := (encode_mod m (Crypto.P256.ModMul.referenceValue m value 1)).trans (raw.mul_right radix)
  have simplify := (invert_radix m coprime).mul_left (value : Int)
  rw [Int.mul_one] at simplify
  have compatible : (value : Int) * radix.gcdA m * (radix : Int) =
      (value : Int) * ((radix : Int) * radix.gcdA m) := by ring
  rw [compatible] at out
  have same := out.trans simplify
  change (encodeMont m _ : Int) % m = (value : Int) % m at same
  have small : encodeMont m (Crypto.P256.ModMul.referenceValue m value 1) < m := Nat.mod_lt _ positive
  rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt bounded] at same
  exact_mod_cast same

theorem multiply_encoded (m x y : Nat) (positive : 0 < m) (coprime : Nat.Coprime radix m) :
    Crypto.P256.ModMul.referenceValue m (encodeMont m x) (encodeMont m y) =
      encodeMont m (x * y) := by
  let got := Crypto.P256.ModMul.referenceValue m (encodeMont m x) (encodeMont m y)
  have byValue := (encode_mod m x).mul (encode_mod m y)
  have left : (got : Int) ≡ (x : Int) * radix * ((y : Int) * radix) * radix.gcdA m [ZMOD m] := by
    change (Crypto.P256.ModMul.referenceValue m (encodeMont m x) (encodeMont m y) : Int) ≡ _ [ZMOD m]
    rw [nat_reference m _ _ positive]
    exact (Int.mod_modEq _ _).trans (byValue.mul_right _)
  have regroup : (x : Int) * radix * ((y : Int) * radix) * radix.gcdA m =
      ((x : Int) * (y : Int) * radix) * ((radix : Int) * radix.gcdA m) := by ring
  rw [regroup] at left
  have cancel := (invert_radix m coprime).mul_left ((x : Int) * (y : Int) * radix)
  rw [Int.mul_one] at cancel
  have right := (encode_mod m (x * y)).symm
  rw [Int.natCast_mul] at right
  have eq := (left.trans cancel).trans right
  have gotBound : got < m := by
    have bound : (got : Int) < m := by
      change (Crypto.P256.ModMul.referenceValue m (encodeMont m x) (encodeMont m y) : Int) < _
      rw [nat_reference m _ _ positive]
      exact Int.emod_lt_of_pos _ (by exact_mod_cast positive)
    exact_mod_cast bound
  change (got : Int) % m = (encodeMont m (x * y) : Int) % m at eq
  have encodedBound : encodeMont m (x * y) < m := Nat.mod_lt _ positive
  rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt gotBound, Nat.mod_eq_of_lt encodedBound] at eq
  exact_mod_cast eq

end Crypto.P256.ModPow
