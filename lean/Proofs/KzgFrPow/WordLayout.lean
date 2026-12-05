import Proofs.KzgFrPow.ExponentWords

set_option autoImplicit false

namespace Crypto.Kzg.FrPow

open Crypto.P256.ModAdd (Words B)

def limbAt (words : Words) : Nat → BitVec 64
  | 0 => words.low
  | 1 => words.midLow
  | 2 => words.midHigh
  | _ => words.high

private theorem divide_limb (word : BitVec 64) (tail : Nat) :
    (word.toNat + B * tail) / B = tail := by
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt word.isLt, Nat.zero_add]

private theorem isolate_limb (word : BitVec 64) (tail : Nat) :
    (word.toNat + B * tail) % B = word.toNat := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt word.isLt]

private theorem grouped (w : Words) :
    w.value = w.low.toNat + B * (w.midLow.toNat + B * (w.midHigh.toNat + B * w.high.toNat)) := by
  unfold Words.value
  ring

theorem value_limb (w : Words) (i : Nat) (fit : i < 4) :
    limb w.value i = limbAt w i := by
  apply BitVec.eq_of_toNat_eq
  simp only [limb, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have step1 : w.value / B = w.midLow.toNat + B * (w.midHigh.toNat + B * w.high.toNat) := by
    rw [grouped, divide_limb]
  have step2 : w.value / B / B = w.midHigh.toNat + B * w.high.toNat := by rw [step1, divide_limb]
  have step3 : w.value / B / B / B = w.high.toNat := by rw [step2, divide_limb]
  interval_cases i
  · change w.value / 1 % B = w.low.toNat
    rw [Nat.div_one, grouped, isolate_limb]
  · change w.value / B % B = w.midLow.toNat
    rw [step1, isolate_limb]
  · change w.value / (B * B) % B = w.midHigh.toNat
    rw [← Nat.div_div_eq_div_mul, step2, isolate_limb]
  · change w.value / ((B * B) * B) % B = w.high.toNat
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, step3, Nat.mod_eq_of_lt w.high.isLt]

theorem limbs_fit (words : Words) : words.value < 2 ^ 256 := words.value_lt

end Crypto.Kzg.FrPow
