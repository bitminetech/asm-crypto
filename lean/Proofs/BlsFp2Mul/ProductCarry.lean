import Proofs.BlsFpMul.Words

namespace Crypto.BlsFp2Mul

open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack pack_append pack_lt addWords addWords_no_wrap addWords_length
  lowProducts highProducts product_value)
open Crypto.BlsFpMul (radix wordRadix)

def appendProduct (previous multiplicand : List Word) (digit : Word) : List Word :=
  let low := lowProducts multiplicand digit
  let high := highProducts multiplicand digit
  let lower := (addWords (previous ++ [0]) (low ++ [0]) false).1
  (addWords lower (0 :: high) false).1

theorem append_product (previous multiplicand : List Word) (digit : Word)
    (previousSize : previous.length = 6) (inputSize : multiplicand.length = 6) :
    pack (appendProduct previous multiplicand digit) = pack previous + pack multiplicand * digit.toNat := by
  let low := lowProducts multiplicand digit
  let high := highProducts multiplicand digit
  let mid := (addWords (previous ++ [0]) (low ++ [0]) false).1
  have sizeLo : (previous ++ [(0 : Word)]).length = (low ++ [(0 : Word)]).length := by
    simp only [low, lowProducts, List.length_map, List.length_append, List.length_cons, List.length_nil,
      previousSize, inputSize]
  have sizeMid : mid.length = 7 := by
    simp only [mid, addWords_length _ _ false sizeLo, List.length_append, previousSize, List.length_cons,
      List.length_nil]
  have sizeHi : mid.length = ((0 : Word) :: high).length := by simp [sizeMid, high, highProducts, inputSize]
  have lowPack : pack (low ++ [(0 : Word)]) = pack low := by simp [pack_append, pack]
  have previousPack : pack (previous ++ [(0 : Word)]) = pack previous := by simp [pack_append, pack]
  have highPack : pack ((0 : Word) :: high) = wordRadix * pack high := by simp [pack]
  have product := product_value multiplicand digit
  change pack low + wordRadix * pack high = pack multiplicand * digit.toNat at product
  have leftBound : pack multiplicand < radix := by simpa [inputSize] using pack_lt multiplicand
  have previousBound : pack previous < radix := by simpa [previousSize] using pack_lt previous
  have resultBound : pack previous + pack multiplicand * digit.toNat < wordRadix ^ 7 := by
    have prod : pack multiplicand * digit.toNat ≤ (radix - 1) * (wordRadix - 1) :=
      Nat.mul_le_mul (by omega) (Nat.le_pred_of_lt digit.isLt)
    norm_num [wordRadix, radix] at previousBound prod ⊢
    omega
  have lowFit : pack (previous ++ [0]) + pack (low ++ [0]) + false.toNat <
      wordRadix ^ (previous ++ [0]).length := by
    rw [previousPack, lowPack, Bool.toNat_false, Nat.add_zero]
    simp only [List.length_append, previousSize, List.length_cons, List.length_nil]
    exact (Nat.add_le_add_left (show pack low ≤ pack multiplicand * digit.toNat by omega) _).trans_lt resultBound
  have middle : pack mid = pack previous + pack low := by
    simp only [mid, addWords_no_wrap _ _ false sizeLo lowFit, previousPack, lowPack,
      Bool.toNat_false, Nat.add_zero]
  have highFit : pack mid + pack ((0 : Word) :: high) + false.toNat < wordRadix ^ mid.length := by
    rw [middle, highPack, sizeMid, Bool.toNat_false, Nat.add_zero, Nat.add_assoc, product]
    exact resultBound
  change pack (addWords mid (0 :: high) false).1 = _
  rw [addWords_no_wrap _ _ false sizeHi highFit, Bool.toNat_false, Nat.add_zero,
    middle, highPack, Nat.add_assoc, product]

theorem append_product_size (previous multiplicand : List Word) (digit : Word)
    (previousSize : previous.length = 6) (inputSize : multiplicand.length = 6) :
    (appendProduct previous multiplicand digit).length = 7 := by
  unfold appendProduct
  have lower : (previous ++ [(0 : Word)]).length = (lowProducts multiplicand digit ++ [(0 : Word)]).length := by
    simp [previousSize, inputSize, lowProducts]
  have middle := addWords_length _ _ false lower
  have upper : (addWords (previous ++ [(0 : Word)]) (lowProducts multiplicand digit ++ [(0 : Word)]) false).1.length =
      ((0 : Word) :: highProducts multiplicand digit).length := by
    rw [middle]
    simp [previousSize, inputSize, highProducts]
  rw [addWords_length _ _ false upper, middle]
  simp [previousSize]

end Crypto.BlsFp2Mul
