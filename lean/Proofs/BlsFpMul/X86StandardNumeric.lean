import Proofs.BlsFpMul.X86StandardEntry

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words subLimbs modulus modulusWords_value)
open Crypto.Kzg.FrMul (pack pack_append pack_lt)
open Crypto.Kzg.FrMul.X86_64 (inputWord)

def roundPlan : List (Word × Nat) := [(0#64, 3), (8#64, 4), (16#64, 4), (24#64, 4), (32#64, 4), (40#64, 4)]

def wordsAt (m : Mem) (p : Word) : List Word :=
  [m.readSize .q p, m.readSize .q (p + 8#64), m.readSize .q (p + 16#64), m.readSize .q (p + 24#64),
    m.readSize .q (p + 32#64), m.readSize .q (p + 40#64)]

private theorem input_words (s : Cpu) : fetchedLeft s = wordsAt s.mem (s.regs.get .rsi) := by
  simp [fetchedLeft, inputWord, wordsAt]

private theorem digit_words (s : Cpu) :
    digitsOn s roundPlan = (wordsAt s.mem (s.regs.get .rbx)).map BitVec.toNat := by
  simp [digitsOn, roundPlan, inputWord, wordsAt]

def afterSave (s : Cpu) : Cpu := { s with mem := entryMemory s }

structure Inputs (s : Cpu) (base : Word) : Prop where
  live : s.ms = none
  entry : s.rip = base
  pool : modulusWords (afterSave s) base = Crypto.BlsFpNeg.modulusWords
  inverse : constantWord (afterSave s) base 48 = BitVec.ofNat 64 negInverse
  right : pack (wordsAt (afterSave s).mem (s.regs.get .rsi)) < modulus

private theorem accumulator_shape (s : Cpu) :
    accumulatorWords s = limbs (accumWords s) ++ [s.regs.get .r14] := rfl

private theorem packed (s : Cpu) : pack (accumulatorWords s) = (accumWords s).value + radix * (s.regs.get .r14).toNat := by
  rw [accumulator_shape, pack_append, limbs_value]
  simp only [limbs, List.length_cons, List.length_nil, pack, Nat.mul_zero, Nat.add_zero]

private theorem modulus_value (s : Cpu) (base : Word) :
    (modulusWords s base).value = pack (correctionConstants s base) := by
  rw [← limbs_value]
  simp only [modulusWords, modulusAddress, correctionConstants, constantWord,
    limbs, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

private theorem pack_eq_encoded (words : List Word) : pack words = encoded (words.map BitVec.toNat) := by
  induction words with
  | nil => rfl
  | cons word rest ih => simp only [pack, List.map_cons, encoded, ← ih]

structure AccumulatorResult (s out : Cpu) (base : Word) : Prop where
  fits : (accumWords out).value < 2 * modulus
  high : out.regs.get .r14 = 0#64
  pc : out.rip = base + 2075#64
  memory : out.mem = (afterSave s).mem
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  output : out.regs.get .rdi = s.regs.get .rdi
  value : (accumWords out).value =
    ((wordsAt (afterSave s).mem (s.regs.get .rsi)).map BitVec.toNat).foldl
      (step (pack (wordsAt (afterSave s).mem (s.regs.get .rdi)))) 0

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem round_result (s : Cpu) (base : Word) (can : Inputs s base) :
    AccumulatorResult s (execute (roundSequence 48 roundPlan) (execute entry s)) base := by
  let ready := execute entry s
  let out := execute (roundSequence 48 roundPlan) ready
  let left := pack (wordsAt (afterSave s).mem (s.regs.get .rdi))
  let right := (wordsAt (afterSave s).mem (s.regs.get .rsi)).map BitVec.toNat
  have init : EntryFrame s ready := entry_effect s can.live
  have pc0 : ready.rip = base + BitVec.ofNat 64 48 := by rw [init.pc, can.entry]
  have table : constantWord ready base = constantWord (afterSave s) base := by
    funext off
    simp only [constantWord, afterSave, init.memory]
  have inverse : constantWord ready base 48 = BitVec.ofNat 64 negInverse := by rw [table]; exact can.inverse
  have pool : pack (correctionConstants ready base) = modulus := by
    simp only [correctionConstants, table]
    change pack (correctionConstants (afterSave s) base) = modulus
    rw [← modulus_value, can.pool, modulusWords_value]
  have before : accumulation ready [] := init.zero
  obtain ⟨computed, frame⟩ := rounds_numeric ready base 48 roundPlan [] init.live pc0 (by decide +kernel)
    (by simp) inverse pool before
  have frameMemory : out.mem = (afterSave s).mem := frame.memory.trans init.memory
  have inputs : pack (fetchedLeft out) = left := by
    have same : out.regs.get .rsi = ready.regs.get .rsi := frame.kept .rsi (by simp [fixedRegisters])
    rw [input_words, frameMemory, same, init.input]
  have digits : digitsOn ready roundPlan = right := by
    rw [digit_words, init.memory, init.pair]
    rfl
  have numerical : pack (accumulatorWords out) = right.foldl (step left) 0 := by
    have formula : pack (accumulatorWords out) = ([] ++ digitsOn ready roundPlan).foldl (step (pack (fetchedLeft out))) 0 := computed
    rw [List.nil_append, digits, inputs] at formula
    exact formula
  have rightFits : encoded right < modulus := by
    rw [← pack_eq_encoded]
    exact can.right
  have bound : right.foldl (step left) 0 < 2 * modulus :=
    accumulation_reduced_bound left right rfl (pack_lt (wordsAt (afterSave s).mem (s.regs.get .rdi))) rightFits
  have high := final_high_zero (accumWords out) (out.regs.get .r14) (by rwa [← accumulator_shape, numerical])
  have low : (accumWords out).value = right.foldl (step left) 0 := by
    rw [packed, high] at numerical
    simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] using numerical
  have sp := (frame.kept .rsp (by simp [fixedRegisters])).trans init.stack
  have dst := (frame.kept .rdi (by simp [fixedRegisters])).trans init.output
  have small : (accumWords out).value < 2 * modulus := by rw [low]; exact bound
  exact ⟨small, high, frame.pc, frameMemory, frame.live, sp, dst, low⟩

def reductionCode : List Instr := compareCode ++ selectCode

private theorem reduction_effect (s : Cpu) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + 2075#64) (top : s.regs.get .r14 = 0#64)
    (pool : modulusWords s base = Crypto.BlsFpNeg.modulusWords) :
    let reduced := execute reductionCode s
    accumWords reduced = reduceOnce (accumWords s) ∧
      reduced.mem = s.mem ∧ reduced.ms = none ∧ reduced.regs.get .rsp = s.regs.get .rsp := by
  let diff := execute compareCode s
  let answer := subLimbs (accumWords s) (modulusWords s base)
  obtain ⟨words, cf, input, mem, live', sp⟩ := difference_effect s base live pc top
  obtain ⟨picked, mem', live'', sp'⟩ := select_effect diff live'
  have label : diff.flags.cf = answer.2 := cf
  have orig : accumWords diff = accumWords s := input
  have difference : diffWords diff = answer.1 := words
  change accumWords (execute reductionCode s) = _ ∧ _
  rw [reductionCode, execute_append]
  refine ⟨?_, mem'.trans mem, live'', sp'.trans sp⟩
  change accumWords (execute selectCode diff) = (if diff.flags.cf then accumWords diff else diffWords diff) at picked
  rw [label, orig, difference] at picked
  simpa only [reduceOnce, answer, pool] using picked

theorem numeric_result (s : Cpu) (base : Word) (can : Inputs s base) :
    let out := execute reductionCode (execute (roundSequence 48 roundPlan) (execute entry s))
    (accumWords out).value = referenceValue (pack (wordsAt (afterSave s).mem (s.regs.get .rdi)))
      (pack (wordsAt (afterSave s).mem (s.regs.get .rsi))) ∧
      out.mem = (afterSave s).mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp - 56#64 := by
  let wide := execute (roundSequence 48 roundPlan) (execute entry s)
  let reduced := execute reductionCode wide
  have rounds : AccumulatorResult s wide base := round_result s base can
  have pool : modulusWords wide base = Crypto.BlsFpNeg.modulusWords := by
    simpa only [modulusWords, rounds.memory] using can.pool
  obtain ⟨result, memory, live, stack⟩ := reduction_effect wide base rounds.live rounds.pc rounds.high pool
  refine ⟨?_, memory.trans rounds.memory, live, stack.trans rounds.stack⟩
  let left := pack (wordsAt (afterSave s).mem (s.regs.get .rdi))
  let right := wordsAt (afterSave s).mem (s.regs.get .rsi)
  have reducedNumber := reduce left (right.map BitVec.toNat) rfl (pack_lt (wordsAt (afterSave s).mem (s.regs.get .rdi)))
    (show encoded (right.map BitVec.toNat) < modulus from by rw [← pack_eq_encoded]; exact can.right)
  change (accumWords reduced).value = referenceValue left (pack right)
  rw [show accumWords reduced = _ from result, reduceOnce_value, rounds.value, pack_eq_encoded right]
  exact reducedNumber

end Crypto.BlsFpMul.X86_64.StandardCall
