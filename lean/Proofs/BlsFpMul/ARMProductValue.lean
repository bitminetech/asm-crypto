import Proofs.BlsFpMul.ARMProducts

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack lowProducts highProducts pack_lt pack_append addWords_no_wrap product_value wordRadix)

private theorem keep_multiplicand (s : Arm64.State) (offset : Word) :
    multiplicand (runDecoded (addLowProducts offset) s) = multiplicand s := by
  let preserved : Nat → Bool := fun r => decide (3 ≤ r ∧ r ≤ 8)
  have frame : RegisterFrame preserved s (runDecoded (addLowProducts offset) s) :=
    decoded_register_frame _ _ _ (by rfl)
  have h3 : (runDecoded (addLowProducts offset) s).readReg64 .x3 = s.readReg64 .x3 :=
    frame.regs 3#5 (by decide)
  have h4 : (runDecoded (addLowProducts offset) s).readReg64 .x4 = s.readReg64 .x4 :=
    frame.regs 4#5 (by decide)
  have h5 : (runDecoded (addLowProducts offset) s).readReg64 .x5 = s.readReg64 .x5 :=
    frame.regs 5#5 (by decide)
  have h6 : (runDecoded (addLowProducts offset) s).readReg64 .x6 = s.readReg64 .x6 :=
    frame.regs 6#5 (by decide)
  have h7 : (runDecoded (addLowProducts offset) s).readReg64 .x7 = s.readReg64 .x7 :=
    frame.regs 7#5 (by decide)
  have h8 : (runDecoded (addLowProducts offset) s).readReg64 .x8 = s.readReg64 .x8 :=
    frame.regs 8#5 (by decide)
  simp only [multiplicand, h3, h4, h5, h6, h7, h8]

set_option maxHeartbeats 2200000 in
theorem products_value (s : Arm64.State) (offset : Word)
    (read : s.mem.canRead (s.readReg64 .x2 + offset) 8 = true) :
    let digit := s.mem.read64 (s.readReg64 .x2 + offset)
    let out := runDecoded (addLowProducts offset ++ addHighProducts) s
    pack (accumulator out) = pack (lowAccumulator s) + pack (multiplicand s) * digit.toNat ∧
      out.mem = s.mem ∧ out.status = s.status := by
  let digit := s.mem.read64 (s.readReg64 .x2 + offset)
  let t := runDecoded (addLowProducts offset) s
  obtain ⟨lo, readDigit, mem₀, status₀⟩ := low_effect s offset read
  obtain ⟨hi, mem₁, status₁⟩ := high_effect t
  rw [readDigit, keep_multiplicand] at hi
  let low := lowProducts (multiplicand s) digit
  let high := highProducts (multiplicand s) digit
  have lowBound : pack low < wordRadix ^ 6 := by
    simpa only [low, lowProducts, List.length_map, multiplicand, List.length_cons, List.length_nil] using pack_lt low
  have highBound : pack high < wordRadix ^ 6 := by
    simpa only [high, highProducts, List.length_map, multiplicand, List.length_cons, List.length_nil] using pack_lt high
  have tBound : pack (lowAccumulator s) < wordRadix ^ 7 := by
    simpa only [lowAccumulator, List.length_cons, List.length_nil] using pack_lt (lowAccumulator s)
  have lowSize : (lowAccumulator s ++ [0]).length = (low ++ [0, 0]).length := by
    simp [lowAccumulator, low, lowProducts, multiplicand]
  have padLeft : pack (lowAccumulator s ++ [0]) = pack (lowAccumulator s) := by simp [pack_append, pack]
  have padLow : pack (low ++ [0, 0]) = pack low := by simp [pack_append, pack]
  have padHigh : pack (high ++ [0]) = pack high := by simp [pack_append, pack]
  have lowFit : pack (lowAccumulator s ++ [0]) + pack (low ++ [0, 0]) + false.toNat <
      wordRadix ^ (lowAccumulator s ++ [0]).length := by
    rw [padLeft, padLow, Bool.toNat_false, Nat.add_zero]
    change pack (lowAccumulator s) + pack low < wordRadix ^ 8
    norm_num [wordRadix] at tBound lowBound ⊢
    omega
  have first : pack (accumulator t) = pack (lowAccumulator s) + pack low := by
    rw [lo]
    simpa only [padLeft, padLow, Bool.toNat_false, Nat.add_zero] using addWords_no_wrap _ _ false lowSize lowFit
  have highSize : (upperAccumulator t).length = (high ++ [0]).length := by
    simp [upperAccumulator, high, highProducts, multiplicand]
  have remaining : wordRadix * pack (upperAccumulator t) ≤ pack (lowAccumulator s) + pack low := by
    rw [← first, accumulator, pack]
    exact Nat.le_add_left _ _
  have highFit : pack (upperAccumulator t) + pack (high ++ [0]) + false.toNat <
      wordRadix ^ (upperAccumulator t).length := by
    rw [padHigh, Bool.toNat_false, Nat.add_zero]
    change pack (upperAccumulator t) + pack high < wordRadix ^ 7
    apply Nat.lt_of_mul_lt_mul_left (a := wordRadix)
    rw [Nat.mul_add]
    norm_num [wordRadix] at remaining tBound lowBound highBound ⊢
    omega
  have second := addWords_no_wrap _ _ false highSize highFit
  simp only [padHigh, Bool.toNat_false, Nat.add_zero] at second
  simp only [run_append]
  refine ⟨?_, mem₁.trans mem₀, status₁.trans status₀⟩
  change pack (accumulator (runDecoded addHighProducts t)) = _
  rw [hi, pack, second]
  calc
    _ = pack (accumulator t) + wordRadix * pack high := by simp only [accumulator, pack]; ring
    _ = pack (lowAccumulator s) + (pack low + wordRadix * pack high) := by rw [first, Nat.add_assoc]
    _ = _ := by rw [show pack low + wordRadix * pack high = _ from product_value (multiplicand s) digit]

end Crypto.BlsFpMul.ARM64
