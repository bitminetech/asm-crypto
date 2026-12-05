import Proofs.BlsFpNeg.Limbs

namespace Crypto.BlsFpSignBit

open Crypto.BlsFpNeg (Words modulusWords modulusWords_value modulus subLimbs subLimbs_value subLimbs_no_borrow)

theorem subtraction_borrow (x y : Words) : (subLimbs x y).2 = decide (x.value < y.value) := by
  have invariant := subLimbs_value x y
  have capacity := (subLimbs x y).1.value_lt
  cases borrow : (subLimbs x y).2 with
  | false =>
    simp only [borrow, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at invariant
    exact (decide_eq_false (by omega)).symm
  | true =>
    simp only [borrow, Bool.toNat_true, Nat.mul_one] at invariant
    exact (decide_eq_true (by omega)).symm

def signWord (value : Words) : BitVec 64 :=
  BitVec.ofNat 64 ((subLimbs (subLimbs modulusWords value).1 value).2.toNat)

theorem sign_word_value (value : Words) (valid : value.value < modulus) :
    signWord value = BitVec.ofNat 64 (decide (modulus - value.value < value.value)).toNat := by
  have bound : value.value ≤ modulusWords.value := by rw [modulusWords_value]; omega
  rw [signWord, subtraction_borrow, subLimbs_no_borrow _ _ bound, modulusWords_value]

end Crypto.BlsFpSignBit
