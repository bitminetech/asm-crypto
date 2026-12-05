import Proofs.P256ModPow.Arithmetic

namespace Crypto.P256.ModPow

open Crypto.P256.ModMul (radix)

def round (m base exponent bit acc : Nat) : Nat :=
  let square := Crypto.P256.ModMul.referenceValue m acc acc
  if exponent.testBit bit then Crypto.P256.ModMul.referenceValue m square base else square

private theorem split_bit (value bit : Nat) :
    value / 2 ^ bit = 2 * (value / 2 ^ (bit + 1)) + (value.testBit bit).toNat := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  let x := value / 2 ^ bit
  change x = 2 * (x / 2) + (decide (x % 2 = 1)).toNat
  by_cases h : x % 2 = 1
  · simp only [h, decide_true, Bool.toNat_true]
    omega
  · simp only [h, decide_false, Bool.toNat_false]
    omega

theorem round_correct (m base exponent bit : Nat) (positive : 0 < m) (coprime : Nat.Coprime radix m)
    (reduced : base < m) :
    round m base exponent bit (referenceValue m base (exponent / 2 ^ (bit + 1))) =
      referenceValue m base (exponent / 2 ^ bit) := by
  let x := decodeMont m base
  let previous := exponent / 2 ^ (bit + 1)
  have sameBase : encodeMont m x = base := decode_encode m base positive coprime reduced
  have power : x ^ previous * x ^ previous = x ^ (2 * previous) := by
    rw [Nat.mul_comm 2 previous, pow_mul, pow_two]
  unfold round
  change (if exponent.testBit bit then
      Crypto.P256.ModMul.referenceValue m (Crypto.P256.ModMul.referenceValue m (encodeMont m (x ^ previous))
        (encodeMont m (x ^ previous))) base else
      Crypto.P256.ModMul.referenceValue m (encodeMont m (x ^ previous)) (encodeMont m (x ^ previous))) =
    encodeMont m (x ^ (exponent / 2 ^ bit))
  have width : exponent / 2 ^ bit = 2 * previous + (exponent.testBit bit).toNat := split_bit _ _
  rw [multiply_encoded m _ _ positive coprime, power, width, pow_add]
  split
  · rename_i chosen
    simp only [chosen, Bool.toNat_true, pow_one]
    nth_rw 1 [← sameBase]
    exact multiply_encoded m _ _ positive coprime
  · rename_i rejected
    have bit_clear : exponent.testBit bit = false := Bool.eq_false_iff.mpr rejected
    simp only [bit_clear, Bool.toNat_false, pow_zero, mul_one]

theorem initial (m base exponent : Nat) (bounded : exponent < 2 ^ 256) :
    referenceValue m base (exponent / 2 ^ 256) = encodeMont m 1 := by
  rw [Nat.div_eq_of_lt bounded, referenceValue, pow_zero]

theorem reduced_reference (m base exponent : Nat) (positive : 0 < m) :
    referenceValue m base exponent < m := Nat.mod_lt _ positive

end Crypto.P256.ModPow
