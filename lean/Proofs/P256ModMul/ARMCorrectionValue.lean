import Proofs.P256ModMul.ARMCorrections
import Proofs.P256ModMul.Montgomery

namespace Crypto.P256.ModMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word mulWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack pack_lt pack_append addWords_no_wrap lowProducts highProducts product_value pack_drop_low)
open Crypto.Kzg.FrMul.ARM64 (TableReads)

private def keepTable (r : Nat) : Bool := decide (r = 3)

def correct : List Arm64.Instr := factor ++ addLowCorrection ++ addHighCorrection

private theorem low_word (s : Arm64.State) : (s.readReg64 .x8).toNat = pack (accumulator s) % wordRadix := by
  change (s.readReg64 .x8).toNat = ((s.readReg64 .x8).toNat + wordRadix * pack (upperAccumulator s)) % wordRadix
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.readReg64 .x8).isLt]

private theorem factor_word (s : Arm64.State) (read : s.mem.canRead (s.readReg64 .x3 + 32#64) 8 = true) :
    ((runDecoded factor s).readReg64 .x15).toNat =
      correctionWord (s.mem.read64 (s.readReg64 .x3 + 32#64)).toNat (pack (accumulator s)) := by
  have factor := (factor_effect s read).1
  rw [factor, mulWords, BitVec.toNat_ofNat, correctionWord, low_word]

private theorem table_after_factor (s : Arm64.State) :
    (runDecoded factor s).readReg64 .x3 = s.readReg64 .x3 :=
  (decoded_register_frame keepTable factor s (by decide +kernel)).regs 3#5 (by decide)

private theorem table_after_low (s : Arm64.State) :
    (runDecoded addLowCorrection s).readReg64 .x3 = s.readReg64 .x3 :=
  (decoded_register_frame keepTable addLowCorrection s (by decide +kernel)).regs 3#5 (by decide)

attribute [local irreducible] runDecoded

set_option maxHeartbeats 4500000 in
theorem correction_numeric (s : Arm64.State)
    (grant : TableReads s.mem (s.readReg64 .x3))
    (read : s.mem.canRead (s.readReg64 .x3 + 32#64) 8 = true)
    (bound : pack (accumulator s) < 2 * wordRadix ^ 5) :
    let out := runDecoded correct s
    let total := pack (accumulator s)
    pack (lowAccumulator out) = (total + correctionWord (s.mem.read64 (s.readReg64 .x3 + 32#64)).toNat total * pack (tableWords s)) / wordRadix ∧
      out.mem = s.mem ∧ out.status = s.status := by
  let withFactor := runDecoded factor s
  let lower := runDecoded addLowCorrection withFactor
  let word := withFactor.readReg64 .x15
  let low := lowProducts (tableWords s) word
  let high := highProducts (tableWords s) word
  obtain ⟨_, limbs, startMem, startStatus⟩ := factor_effect s read
  have allowed : TableReads withFactor.mem (withFactor.readReg64 .x3) := by
    rw [startMem, table_after_factor]
    exact grant
  have factorBase : withFactor.readReg64 .x3 = s.readReg64 .x3 := table_after_factor s
  have factorMemory : withFactor.mem = s.mem := startMem
  have originalTable : tableWords withFactor = tableWords s := by simp only [tableWords, factorMemory, factorBase]
  obtain ⟨lowEffect, sameFactor, middleMem, middleStatus⟩ := low_correction_effect withFactor allowed
  rw [limbs, originalTable] at lowEffect
  have allowedAgain : TableReads lower.mem (lower.readReg64 .x3) := by
    rw [middleMem, table_after_low]
    exact allowed
  have lowerBase : lower.readReg64 .x3 = withFactor.readReg64 .x3 := table_after_low withFactor
  have lowerMemory : lower.mem = withFactor.mem := middleMem
  have keptTable : tableWords lower = tableWords s := by
    rw [← originalTable]
    simp only [tableWords, lowerMemory, lowerBase]
  obtain ⟨highEffect, finishMem, finishStatus⟩ := high_correction_effect lower allowedAgain
  rw [keptTable, sameFactor] at highEffect
  have boundLo : pack low < wordRadix ^ 4 := by
    simpa only [low, tableWords, lowProducts, List.length_map, List.length_cons, List.length_nil] using pack_lt low
  have boundHi : pack high < wordRadix ^ 4 := by
    simpa only [high, tableWords, highProducts, List.length_map, List.length_cons, List.length_nil] using pack_lt high
  have lenLo : (accumulator s).length = (low ++ [0, 0]).length := by
    simp [accumulator, upperAccumulator, low, tableWords, lowProducts]
  have lenHi : (lowAccumulator lower).length = (high ++ [0]).length := by
    simp [lowAccumulator, high, tableWords, highProducts]
  have padLo : pack (low ++ [0, 0]) = pack low := by simp [pack_append, pack]
  have padHi : pack (high ++ [0]) = pack high := by simp [pack_append, pack]
  have fitLo : pack (accumulator s) + pack (low ++ [0, 0]) + false.toNat <
      wordRadix ^ (accumulator s).length := by
    rw [padLo, Bool.toNat_false, Nat.add_zero]
    change pack (accumulator s) + pack low < wordRadix ^ 6
    norm_num [wordRadix] at bound boundLo ⊢
    omega
  have lowNumber : pack (lowAccumulator lower) = (pack (accumulator s) + pack low) / wordRadix := by
    rw [lowEffect, pack_drop_low, addWords_no_wrap _ _ false lenLo fitLo, padLo, Bool.toNat_false, Nat.add_zero]
  have both : pack (lowAccumulator lower) + pack high =
      (pack (accumulator s) + pack low + wordRadix * pack high) / wordRadix := by
    rw [lowNumber, Nat.add_mul_div_left _ _ (by decide)]
  have fitHi : pack (lowAccumulator lower) + pack (high ++ [0]) + false.toNat <
      wordRadix ^ (lowAccumulator lower).length := by
    rw [padHi, Bool.toNat_false, Nat.add_zero, both]
    change (pack (accumulator s) + pack low + wordRadix * pack high) / wordRadix < wordRadix ^ 5
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    norm_num [wordRadix] at bound boundLo boundHi ⊢
    omega
  have product : pack low + wordRadix * pack high =
      correctionWord (s.mem.read64 (s.readReg64 .x3 + 32#64)).toNat (pack (accumulator s)) * pack (tableWords s) := by
    rw [show pack low + wordRadix * pack high = _ from product_value (tableWords s) word,
      show word.toNat = _ from factor_word s read, Nat.mul_comm]
  simp only [correct, run_append]
  refine ⟨?_, finishMem.trans (middleMem.trans startMem), finishStatus.trans (middleStatus.trans startStatus)⟩
  change pack (lowAccumulator (runDecoded addHighCorrection lower)) = _
  rw [highEffect, addWords_no_wrap _ _ false lenHi fitHi, padHi, Bool.toNat_false, Nat.add_zero,
    both, Nat.add_assoc, product]

end Crypto.P256.ModMul.ARM64
