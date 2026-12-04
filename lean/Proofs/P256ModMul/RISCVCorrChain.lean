import Proofs.P256ModMul.RISCVCorr

namespace Crypto.P256.ModMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Kzg.FrMul (pack pack_append radix wordRadix multiplyAccumulate multiplyLimbs multiplyLimbs_value)

def correctionChain : List Op := correctionLimb 5 0 ++ correctionLimb 6 8 ++ correctionLimb 7 16 ++ correctionLimb 28 24

def constantsWords (s : CPU) : List Word := [constantWord s 0, constantWord s 8, constantWord s 16, constantWord s 24]

private theorem execute_append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem same_constants {s t : CPU} (mem : t.mem = s.mem) (ptr : t.reg 13 = s.reg 13) (off : Addr) :
    constantWord t off = constantWord s off := by rw [constantWord, constantWord, mem, ptr]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem chain_effect (s : CPU) :
    let out := execute correctionChain s
    let expected := multiplyLimbs (constantsWords s) (accumulatorWords s) (s.reg 8) (s.reg 19)
    accumulatorWords out = expected.1 ∧ out.reg 19 = expected.2 ∧ out.mem = s.mem ∧
      ∀ r : Reg, r ∉ [5, 6, 7, 28, 9, 18, 19] → out.reg r = s.reg r := by
  let first := execute (correctionLimb 5 0) s
  let second := execute (correctionLimb 6 8) first
  let third := execute (correctionLimb 7 16) second
  let last := execute (correctionLimb 28 24) third
  obtain ⟨firstValue, carryFirst, memoryFirst⟩ := correction_limb_effect s 5 0 (by decide)
  obtain ⟨secondValue, carrySecond, memorySecond⟩ := correction_limb_effect first 6 8 (by decide)
  obtain ⟨thirdValue, carryThird, memoryThird⟩ := correction_limb_effect second 7 16 (by decide)
  obtain ⟨fourthValue, carryFourth, memoryFourth⟩ := correction_limb_effect third 28 24 (by decide)
  have keep1 (r : Reg) (safe : r ∉ [5, 9, 18, 19]) : first.reg r = s.reg r := correction_limb_keeps s 5 r 0 safe
  have keep2 (r : Reg) (safe : r ∉ [6, 9, 18, 19]) : second.reg r = first.reg r := correction_limb_keeps first 6 r 8 safe
  have keep3 (r : Reg) (safe : r ∉ [7, 9, 18, 19]) : third.reg r = second.reg r := correction_limb_keeps second 7 r 16 safe
  have keep4 (r : Reg) (safe : r ∉ [28, 9, 18, 19]) : last.reg r = third.reg r := correction_limb_keeps third 28 r 24 safe
  have after2 (r : Reg) (a : r ∉ [5, 9, 18, 19]) (b : r ∉ [6, 9, 18, 19]) : second.reg r = s.reg r :=
    (keep2 r b).trans (keep1 r a)
  have after3 (r : Reg) (a : r ∉ [5, 9, 18, 19]) (b : r ∉ [6, 9, 18, 19])
      (c : r ∉ [7, 9, 18, 19]) : third.reg r = s.reg r := (keep3 r c).trans (after2 r a b)
  have mem2 : second.mem = s.mem := memorySecond.trans memoryFirst
  have mem3 : third.mem = s.mem := memoryThird.trans mem2
  have pool1 := same_constants memoryFirst (keep1 13 (by decide)) 8
  have pool2 := same_constants mem2 (after2 13 (by decide) (by decide)) 16
  have pool3 := same_constants mem3 (after3 13 (by decide) (by decide) (by decide)) 24
  have factor1 := keep1 8 (by decide)
  have factor2 := after2 8 (by decide) (by decide)
  have factor3 := after3 8 (by decide) (by decide) (by decide)
  have input1 := keep1 6 (by decide)
  have input2 := after2 7 (by decide) (by decide)
  have input3 := after3 28 (by decide) (by decide) (by decide)
  rw [factor1, pool1, carryFirst, input1] at secondValue carrySecond
  rw [factor2, pool2, carrySecond, input2] at thirdValue carryThird
  rw [factor3, pool3, carryThird, input3] at fourthValue carryFourth
  have orient (a carry accumulator : Word) : multiplyAccumulate (s.reg 8) a carry accumulator =
      multiplyAccumulate a (s.reg 8) carry accumulator := by
    unfold multiplyAccumulate
    have same : Crypto.Poly1305.mulWords (s.reg 8) a = Crypto.Poly1305.mulWords a (s.reg 8) := by
      simp only [Crypto.Poly1305.mulWords, Nat.mul_comm]
    rw [same]
  simp only [orient] at firstValue secondValue thirdValue fourthValue carryFourth
  have run : execute correctionChain s = last := by
    simp only [correctionChain, execute_append, last, third, second, first]
  change accumulatorWords (execute correctionChain s) = _ ∧
    (execute correctionChain s).reg 19 = _ ∧ (execute correctionChain s).mem = _ ∧ _
  rw [run]
  refine ⟨?_, carryFourth, memoryFourth.trans mem3, ?_⟩
  · let n0 := multiplyAccumulate (constantWord s 0) (s.reg 8) (s.reg 19) (s.reg 5)
    let n1 := multiplyAccumulate (constantWord s 8) (s.reg 8) n0.2 (s.reg 6)
    let n2 := multiplyAccumulate (constantWord s 16) (s.reg 8) n1.2 (s.reg 7)
    let n3 := multiplyAccumulate (constantWord s 24) (s.reg 8) n2.2 (s.reg 28)
    change [last.reg 5, last.reg 6, last.reg 7, last.reg 28] = [n0.1, n1.1, n2.1, n3.1]
    rw [keep4 5 (by decide), keep4 6 (by decide), keep4 7 (by decide), keep3 5 (by decide), keep3 6 (by decide),
      keep2 5 (by decide), firstValue, secondValue, thirdValue, fourthValue]
  · intro r outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨a, b, c, d, lo, hi, carry⟩ := outside
    have kept (dst : Reg) (other : r ≠ dst) : r ∉ [dst, 9, 18, 19] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨other, lo, hi, carry⟩
    exact (keep4 r (kept 28 d)).trans (after3 r (kept 5 a) (kept 6 b) (kept 7 c))

private theorem factored_acc (s : CPU) : accumulatorWords (execute factorAndClear s) = accumulatorWords s := by
  simp only [accumulatorWords, factor_keeps s 5 (by decide) (by decide),
    factor_keeps s 6 (by decide) (by decide), factor_keeps s 7 (by decide) (by decide),
    factor_keeps s 28 (by decide) (by decide)]

def correct : List Op := (factorAndClear ++ correctionChain) ++ shiftBody

theorem correct_shape : factor ++ correction ++ extendCorrection ++ shiftLimb = correct := by
  simp only [correct, factorAndClear, correction, correctionChain, shiftBody, List.append_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem correct_numeric (s : CPU) (bounded : (s.reg 30).toNat < wordRadix - 1) :
    let out := execute correct s
    pack (shiftedWords out) = (pack (accumulatorWide s) + correctionWord (constantWord s 32).toNat (pack (accumulatorWide s)) *
      pack (constantsWords s)) / wordRadix ∧ out.mem = s.mem := by
  let withFactor := execute factorAndClear s
  let chain := execute correctionChain withFactor
  obtain ⟨_, clear, loadedMemory⟩ := factor_effect s
  obtain ⟨words, carry, memory, kept⟩ := chain_effect withFactor
  have factorNat : (withFactor.reg 8).toNat = correctionWord (constantWord s 32).toNat (pack (accumulatorWide s)) := factor_value s
  have reset : withFactor.reg 19 = 0#64 := clear
  have pointer : withFactor.reg 13 = s.reg 13 := factor_keeps s 13 (by decide) (by decide)
  have samePool : constantsWords withFactor = constantsWords s := by
    have loaded : withFactor.mem = s.mem := loadedMemory
    simp only [constantsWords, same_constants loaded pointer]
  have oldLow : accumulatorWords withFactor = accumulatorWords s := factored_acc s
  have fifth : chain.reg 29 = s.reg 29 := (kept 29 (by decide)).trans (factor_keeps s 29 (by decide) (by decide))
  have sixth : chain.reg 30 = s.reg 30 := (kept 30 (by decide)).trans (factor_keeps s 30 (by decide) (by decide))
  have fit : (chain.reg 30).toNat < wordRadix - 1 := by rw [sixth]; exact bounded
  have currentCount : (accumulatorWords s).length = 4 := rfl
  have afterCount : (accumulatorWords chain).length = 4 := rfl
  have product := multiplyLimbs_value (constantsWords withFactor) (accumulatorWords withFactor)
    (withFactor.reg 8) (withFactor.reg 19) rfl
  change accumulatorWords chain = _ at words
  change chain.reg 19 = _ at carry
  have count : (constantsWords withFactor).length = 4 := rfl
  change pack (multiplyLimbs _ _ _ _).1 + wordRadix ^ (constantsWords withFactor).length *
    (multiplyLimbs _ _ _ _).2.toNat = _ at product
  rw [count, ← words, ← carry] at product
  rw [samePool, oldLow, reset, factorNat] at product
  have sum : pack (accumulatorWords chain) + radix * (chain.reg 19).toNat =
      pack (constantsWords s) * correctionWord (constantWord s 32).toNat (pack (accumulatorWide s)) + pack (accumulatorWords s) := by
    simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] using product
  have shifted := shift_value chain fit
  let q := correctionWord (constantWord s 32).toNat (pack (accumulatorWide s))
  have beforePacked : pack (accumulatorWide s) =
      pack (accumulatorWords s) + radix * pack [s.reg 29, s.reg 30] := by
    unfold accumulatorWide
    rw [pack_append, currentCount]
  have afterPacked : pack (accumulatorWide chain) =
      pack (accumulatorWords chain) + radix * pack [s.reg 29, s.reg 30] := by
    unfold accumulatorWide
    rw [pack_append, afterCount, fifth, sixth]
  have highSum : pack (accumulatorWide chain) + radix * (chain.reg 19).toNat =
      pack (accumulatorWide s) + q * pack (constantsWords s) := by
    change pack (accumulatorWords chain) + radix * (chain.reg 19).toNat =
      pack (constantsWords s) * q + pack (accumulatorWords s) at sum
    rw [afterPacked, beforePacked]
    calc
      _ = (pack (accumulatorWords chain) + radix * (chain.reg 19).toNat) +
          radix * pack [s.reg 29, s.reg 30] := by ring
      _ = _ := by rw [sum]; ring
  change pack (shiftedWords (execute correct s)) = _ ∧ (execute correct s).mem = _
  rw [correct, execute_append, execute_append]
  refine ⟨shifted.trans (congrArg (fun n => n / wordRadix) highSum), ?_⟩
  exact (shift_effect chain).2.trans (memory.trans loadedMemory)

theorem correction_keeps (s : CPU) (r : Reg) (outside : r ∉ [5, 6, 7, 28, 29, 30, 8, 9, 18, 19]) :
    (execute correct s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨a, b, c, d, e, f, g, h, j, k⟩ := outside
  have inShift : r ∉ [5, 6, 7, 28, 29, 30, 9] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b, c, d, e, f, h⟩
  have inChain : r ∉ [5, 6, 7, 28, 9, 18, 19] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b, c, d, h, j, k⟩
  rw [correct, execute_append, execute_append]
  exact (shift_keeps _ r inShift).trans (((chain_effect (execute factorAndClear s)).2.2.2 r inChain).trans
    (factor_keeps s r g k))

end Crypto.P256.ModMul.RISCV64
