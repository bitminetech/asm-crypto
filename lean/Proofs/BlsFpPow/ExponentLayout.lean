import Proofs.BlsFpPow.DigitWord
import Proofs.BlsFpMul.Words

namespace Crypto.BlsFpPow

open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpMul (limbs limbs_value wordRadix)
open Crypto.Kzg.FrMul (pack)

private theorem pack_read (words : List (BitVec 64)) (i : Nat) (inside : i < words.length) :
    pack words / wordRadix ^ i % wordRadix = words[i].toNat := by
  induction words generalizing i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero =>
      change (head.toNat + wordRadix * pack tail) / 1 % wordRadix = head.toNat
      rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt head.isLt]
    | succ i =>
      have later : i < tail.length := by simp at inside; exact inside
      have divide : (head.toNat + wordRadix * pack tail) / wordRadix = pack tail := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < wordRadix), Nat.div_eq_of_lt head.isLt, Nat.zero_add]
      change (head.toNat + wordRadix * pack tail) / wordRadix ^ (i + 1) % wordRadix = tail[i].toNat
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, divide]
      exact ih i later

theorem exponent_from_limbs (words : Words) (i : Fin 6) :
    exponentWord words.value i.val = (limbs words)[i.val]'(by simpa [limbs] using i.isLt) := by
  apply BitVec.eq_of_toNat_eq
  rw [exponentWord, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ← limbs_value]
  have power : 2 ^ (64 * i.val) = wordRadix ^ i.val := by rw [Nat.pow_mul]
  rw [power]
  exact pack_read _ _ (by simpa [limbs] using i.isLt)

theorem exponent_value_fits (words : Words) : words.value < 16 ^ 96 := words.value_lt

theorem exponent_encoding (words : Words) : exponentValue words.bytes = words.value := ofLE_words words

end Crypto.BlsFpPow
