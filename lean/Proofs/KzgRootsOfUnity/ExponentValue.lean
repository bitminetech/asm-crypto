import Proofs.KzgRootsOfUnity.Shift
import Proofs.KzgFrPow.WordLayout

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity

open Crypto.Kzg.FrPow (ExponentWords)

theorem exponent_value_eq {e : ExponentWords} {order : Nat} (small : e.value < 2 ^ 256)
    (words : ∀ i < 4, e.word i = (ExponentWords.ofNat (exponent order)).word i) :
    e.value = exponent order := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 256
  · change e.value.testBit i = (ExponentWords.ofNat (exponent order)).value.testBit i
    rw [← e.bit_correct i inside, ← (ExponentWords.ofNat (exponent order)).bit_correct i inside]
    rw [words _ (by omega)]
  · have left : e.value.testBit i = false := by
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 ≤ i)
      exact Nat.testBit_lt_two_pow (small.trans_le bound)
    have right : (exponent order).testBit i = false := by
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 ≤ i)
      exact Nat.testBit_lt_two_pow ((exponent_fits order).trans_le bound)
    exact left.trans right.symm

end Crypto.Kzg.RootsOfUnity
