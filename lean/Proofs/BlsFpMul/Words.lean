import Proofs.BlsFpMul.Montgomery
import Proofs.BlsFpNeg.Limbs
import Proofs.KzgFrMul.Correction

namespace Crypto.BlsFpMul

open Crypto.BlsFpNeg (Words modulus modulusWords modulusWords_value subLimbs subLimbs_value)
open Crypto.Poly1305 (Word addWord addWord_value)
open Crypto.Kzg.FrMul (pack pack_append multiplyLimbs multiplyLimbs_value multiplyLimbs_length
  correctionLimbs correctionLimbs_value)

def limbs (a : Words) : List Word := [a.w0, a.w1, a.w2, a.w3, a.w4, a.w5]

theorem limbs_value (a : Words) : pack (limbs a) = a.value := by
  simp only [limbs, pack, Words.value, Crypto.X25519.Add.B, Nat.mul_zero, Nat.add_zero]
  ring

theorem encoded_limbs (a : Words) : encoded ((limbs a).map BitVec.toNat) = a.value := by
  rw [← limbs_value]
  cases a
  rfl

/-- A 6-limb multiplication-accumulation with two high limbs. -/
def productWords (left acc : List Word) (digit high : Word) : List Word :=
  let result := multiplyLimbs left acc digit 0#64
  let upper := addWord high result.2 false
  result.1 ++ [upper.1, BitVec.ofNat 64 upper.2.toNat]

theorem productWords_value (left acc : List Word) (digit high : Word) (size : left.length = acc.length) :
    pack (productWords left acc digit high) = pack (acc ++ [high]) + pack left * digit.toNat := by
  let result := multiplyLimbs left acc digit 0#64
  let upper := addWord high result.2 false
  have value := multiplyLimbs_value left acc digit 0#64 size
  have length := multiplyLimbs_length left acc digit 0#64 size
  have added := addWord_value high result.2 false
  have digitNat : (BitVec.ofNat 64 upper.2.toNat).toNat = upper.2.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases upper.2 <;> decide)]
  change pack (result.1 ++ [upper.1, BitVec.ofNat 64 upper.2.toNat]) = _
  rw [pack_append, pack_append, length, ← size]
  simp only [pack, Nat.mul_zero, Nat.add_zero, digitNat]
  change pack result.1 + wordRadix ^ left.length * result.2.toNat = pack left * digit.toNat + pack acc + 0 at value
  change upper.1.toNat + wordRadix * upper.2.toNat = high.toNat + result.2.toNat + 0 at added
  rw [Nat.add_zero] at value added
  calc
    _ = (pack result.1 + wordRadix ^ left.length * result.2.toNat) + wordRadix ^ left.length * high.toNat := by
      rw [added]
      ring
    _ = _ := by rw [value]; ring

theorem correction_word_value (low : Word) (tail : List Word) :
    (low * BitVec.ofNat 64 negInverse).toNat = correctionWord (pack (low :: tail)) := by
  have mod : pack (low :: tail) % wordRadix = low.toNat := by
    change (low.toNat + wordRadix * pack tail) % wordRadix = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low.isLt]
  rw [correctionWord, mod, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : negInverse < 2 ^ 64)]

/-- Eight limbs suffice through each product and correction for a full-width first operand. -/
theorem intermediate_bound (a acc digit : Nat) (left : a < radix) (current : acc < radix + modulus)
    (word : digit < wordRadix) :
    let sum := acc + a * digit
    sum + correctionWord sum * modulus < 2 * radix * wordRadix := by
  let sum := acc + a * digit
  have qb : correctionWord sum < wordRadix := Nat.mod_lt _ (by decide)
  have pSmall : modulus < radix := by decide +kernel
  have prod : a * digit ≤ (radix - 1) * (wordRadix - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have corr : correctionWord sum * modulus ≤ (wordRadix - 1) * modulus :=
    Nat.mul_le_mul_right _ (by omega)
  change acc + a * digit + correctionWord sum * modulus < 2 * radix * wordRadix
  norm_num [wordRadix, radix, modulus] at prod corr current ⊢
  omega

/-- The x86-64 and RV64 carry-chain correction models a complete CIOS step. -/
theorem correct_step (a : Words) (cur : List Word) (hi : Word) (digit : Word)
    (first : List Word) (second third : Word)
    (count : cur.length = 6) (shape : productWords (limbs a) cur digit hi = first ++ [second, third])
    (top : third.toNat < wordRadix - 1) :
    pack (correctionLimbs (limbs modulusWords) first
      ((first.headD 0) * BitVec.ofNat 64 negInverse) second third) =
      step a.value (pack (cur ++ [hi])) digit.toNat := by
  have eq := productWords_value (limbs a) cur digit hi (by simpa [limbs] using count.symm)
  rw [shape, limbs_value] at eq
  have sized : first.length = 6 := by
    have len := congrArg List.length shape
    simp only [productWords, List.length_append, List.length_cons, List.length_nil] at len
    change (multiplyLimbs (limbs a) cur digit 0#64).1.length + 2 = first.length + 2 at len
    have len' := multiplyLimbs_length (limbs a) cur digit 0#64 (by simpa [limbs] using count.symm)
    rw [len'] at len
    exact (Nat.add_right_cancel len).symm
  have factor : ((first.headD 0) * BitVec.ofNat 64 negInverse).toNat =
      correctionWord (pack (first ++ [second, third])) := by
    cases first with
    | nil => simp at sized
    | cons hd tl => exact correction_word_value hd (tl ++ [second, third])
  rw [correctionLimbs_value _ _ _ _ _ (by simpa [limbs] using sized.symm) top, factor, eq, limbs_value, modulusWords_value, step, Nat.mul_comm modulus]

/-- The correction morphism drops the seventh limb once the final bound proves it zero. -/
theorem final_high_zero (lower : Words) (high : Word) (bounded : pack (limbs lower ++ [high]) < 2 * modulus) :
    high = 0#64 := by
  rw [pack_append, limbs_value] at bounded
  change lower.value + radix * high.toNat < 2 * modulus at bounded
  have small : 2 * modulus < radix := by decide +kernel
  have eq : high.toNat = 0 := by
    by_contra nonzero
    have large : radix ≤ radix * high.toNat := by simpa using Nat.mul_le_mul_left radix (by omega : 1 ≤ high.toNat)
    omega
  exact BitVec.eq_of_toNat_eq eq

def reduceOnce (a : Words) : Words :=
  let difference := subLimbs a modulusWords
  if difference.2 then a else difference.1

theorem reduceOnce_value (a : Words) :
    (reduceOnce a).value = if a.value < modulus then a.value else a.value - modulus := by
  let difference := subLimbs a modulusWords
  have rule : difference.1.value + modulus = a.value + radix * difference.2.toNat := by
    rw [← modulusWords_value]
    exact subLimbs_value a modulusWords
  have bound := difference.1.value_lt
  change (if difference.2 then a else difference.1).value = _
  cases borrowed : difference.2 with
  | false =>
    simp only [borrowed, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at rule
    have fits : ¬a.value < modulus := by omega
    simp only [Bool.false_eq_true, if_false, fits]
    omega
  | true =>
    have borrows : a.value < modulus := by
      rw [borrowed, Bool.toNat_true, Nat.mul_one] at rule
      change difference.1.value < radix at bound
      omega
    simp only [if_true, borrows]

end Crypto.BlsFpMul
