import Proofs.BlsFp2Mul.WideReduction
import Proofs.KzgFrMul.LimbArithmetic

namespace Crypto.BlsFp2Mul

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radix wordRadix correctionWord step step_equation fold_equation)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack pack_append pack_drop_low addWords addWords_length addWords_no_wrap lowProducts highProducts
  product_value)

def reducedPrefix (t rounds : Nat) : Nat := (List.replicate rounds 0).foldl (step 0) t

private theorem fold_fixed {α β : Type} (f : α → β → α) (x : β) (q : α) (n : Nat) :
    (List.replicate n x).foldl f (f q x) =
      f ((List.replicate n x).foldl f q) x := by
  induction n generalizing q with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    exact ih (f q x)

set_option maxRecDepth 16000 in
theorem prefix_step (t rounds : Nat) :
    reducedPrefix t (rounds + 1) = redcStep (reducedPrefix t rounds) := by
  simp only [reducedPrefix, redcStep, List.replicate_succ, List.foldl_cons]
  exact fold_fixed (step 0) 0 t rounds

theorem prefix_no_wrap (t rounds : Nat) (iterations : rounds < 6)
    (input : t < 2 * modulus * modulus) :
    let current := reducedPrefix t rounds
    current + correctionWord current * modulus < wordRadix ^ (12 - rounds) := by
  let current := reducedPrefix t rounds
  obtain ⟨q, qBound, equation⟩ := fold_equation 0 t (List.replicate (rounds + 1) 0)
  rw [List.length_replicate] at qBound equation
  simp only [Nat.zero_mul, Nat.add_zero] at equation
  change wordRadix ^ (rounds + 1) * reducedPrefix t (rounds + 1) = t + modulus * q at equation
  have rhs : t + modulus * q < radix * radix := by
    have powerBound : wordRadix ^ (rounds + 1) ≤ radix := by
      exact Nat.pow_le_pow_right (by decide : 0 < wordRadix) (by omega)
    have qSmall : q < radix := qBound.trans_le powerBound
    have scaled : modulus * q < modulus * radix := Nat.mul_lt_mul_of_pos_left qSmall (by decide)
    have pBelow : 2 * modulus < radix := by decide +kernel
    have product : t < modulus * radix := input.trans
      ((Nat.mul_lt_mul_of_pos_right pBelow (by decide : 0 < modulus)).trans_eq (Nat.mul_comm radix modulus))
    exact (Nat.add_lt_add product scaled).trans (by
      rw [← Nat.add_mul, ← Nat.two_mul]
      exact Nat.mul_lt_mul_of_pos_right pBelow (by decide : 0 < radix))
  rw [prefix_step, Nat.pow_succ, Nat.mul_assoc, show wordRadix * redcStep current =
    current + correctionWord current * modulus by
      simpa [redcStep] using step_equation 0 current 0] at equation
  change current + correctionWord current * modulus < wordRadix ^ (12 - rounds)
  apply Nat.lt_of_mul_lt_mul_left (a := wordRadix ^ rounds)
  rw [equation, ← Nat.pow_add, show rounds + (12 - rounds) = 12 by omega]
  simpa only [radix, ← Nat.pow_add] using rhs

/-- The assembled low and high add chains represent one carry-free discarded limb
and one exact REDC step. Both chains use the original factor, and the upper chain
starts one limb above the low chain. -/
theorem add_correction (current table : List Word) (factor : Word)
    (tableSize : table.length + 1 ≤ current.length)
    (factorValue : factor.toNat = correctionWord (pack current))
    (tableValue : pack table = modulus)
    (bounded : pack current + correctionWord (pack current) * modulus < wordRadix ^ current.length) :
    let low := lowProducts table factor ++ List.replicate (current.length - table.length) 0
    let high := highProducts table factor ++ List.replicate (current.length - 1 - table.length) 0
    let afterLow := (addWords current low false).1.drop 1
    pack (addWords afterLow high false).1 = redcStep (pack current) := by
  intro low high afterLow
  have lowLength : current.length = low.length := by
    simp only [low, lowProducts, List.length_append, List.length_map, List.length_replicate]
    omega
  have afterLength : afterLow.length = current.length - 1 := by
    simp only [afterLow, List.length_drop, addWords_length _ _ false lowLength]
  have highLength : afterLow.length = high.length := by
    simp only [high, highProducts, afterLength, List.length_append, List.length_map, List.length_replicate]
    omega
  have zeroWords (n : Nat) : pack (List.replicate n (0 : Word)) = 0 := by
    induction n with
    | zero => rfl
    | succ m ih =>
      change 0 + wordRadix * pack (List.replicate m (0 : Word)) = 0
      rw [ih, Nat.mul_zero]
  have lowPack : pack low = pack (lowProducts table factor) := by
    simp only [low, pack_append, zeroWords, Nat.mul_zero, Nat.add_zero]
  have highPack : pack high = pack (highProducts table factor) := by
    simp only [high, pack_append, zeroWords, Nat.mul_zero, Nat.add_zero]
  have total : pack low + wordRadix * pack high = correctionWord (pack current) * modulus := by
    rw [lowPack, highPack, product_value, tableValue, factorValue, Nat.mul_comm modulus]
  have noCarryLow : pack current + pack low + false.toNat < wordRadix ^ current.length := by
    simp only [Bool.toNat_false, Nat.add_zero]
    omega
  have computedLow : pack afterLow = (pack current + pack low) / wordRadix := by
    simp only [afterLow, pack_drop_low, addWords_no_wrap _ _ false lowLength noCarryLow,
      Bool.toNat_false, Nat.add_zero]
  have all : pack afterLow + pack high =
      (pack current + correctionWord (pack current) * modulus) / wordRadix := by
    rw [computedLow, ← total, ← Nat.add_assoc, Nat.add_mul_div_left _ _ (by decide)]
  have noCarryHigh : pack afterLow + pack high + false.toNat < wordRadix ^ afterLow.length := by
    rw [Bool.toNat_false, Nat.add_zero, afterLength, all, Nat.div_lt_iff_lt_mul (by decide)]
    have more : current.length - 1 + 1 = current.length := by omega
    rw [← Nat.pow_succ]
    change _ < wordRadix ^ (current.length - 1 + 1)
    rw [more]
    exact bounded
  rw [addWords_no_wrap _ _ false highLength noCarryHigh, Bool.toNat_false, Nat.add_zero, all]
  rfl

end Crypto.BlsFp2Mul
