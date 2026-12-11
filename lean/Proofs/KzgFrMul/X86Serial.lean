import Proofs.KzgFrMul.X86ABI
import Proofs.KzgFrMul.X86Loop

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd (Words subLimbs)

def roundPlan : List (Word × Nat) := [(0#64, 3), (8#64, 4), (16#64, 4), (24#64, 4)]

def wordsAt (m : Mem) (p : Word) : List Word :=
  [m.readSize .q p, m.readSize .q (p + 8#64), m.readSize .q (p + 16#64), m.readSize .q (p + 24#64)]

private theorem input_words (s : Cpu) : inputWords s = wordsAt s.mem (s.regs.get .rdi) := by
  simp [inputWords, inputWord, wordsAt]

private theorem digit_words (s : Cpu) :
    digitsOn s roundPlan = (wordsAt s.mem (s.regs.get .rbx)).map BitVec.toNat := by
  simp [digitsOn, roundPlan, inputWord, wordsAt]

structure Inputs (s : Cpu) (base : Word) : Prop where
  live : s.ms = none
  entry : s.rip = base
  pool : pack (correctionConstants (pushed s) base) = modulus
  inverse : constantWord (pushed s) base 32 = BitVec.ofNat 64 negInverse
  right : pack (wordsAt (pushed s).mem (s.regs.get .rsi)) < modulus

private theorem packed (s : Cpu) : pack (limbWords s) = (accumWords s).value + radix * (s.regs.get .r12).toNat := by
  simp only [limbWords, List.map_cons, List.map_nil, accumWords, pack, Words.value, Nat.mul_zero, Nat.add_zero]
  ring

private theorem zero_high (s : Cpu) (fits : pack (limbWords s) < radix) : s.regs.get .r12 = 0#64 := by
  rw [packed] at fits
  apply BitVec.eq_of_toNat_eq
  change (s.regs.get .r12).toNat = 0
  by_contra nonzero
  have bound := Nat.mul_le_mul_left radix (show 1 ≤ (s.regs.get .r12).toNat by omega)
  simp only [Nat.mul_one] at bound
  omega

private theorem executed_shape : program = (entry ++ roundSequence 28 roundPlan) ++ exit := by decide +kernel

structure AccumulatorResult (s out : Cpu) (base : Word) : Prop where
  fits : (accumWords out).value < 2 * modulus
  high : out.regs.get .r12 = 0#64
  pc : out.rip = base + 947#64
  memory : out.mem = (pushed s).mem
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp - 40#64
  output : out.regs.get .rsi = s.regs.get .rdx
  reg14 : out.regs.get .r14 = s.regs.get .r14
  reg15 : out.regs.get .r15 = s.regs.get .r15
  value : (accumWords out).value =
    ((wordsAt (pushed s).mem (s.regs.get .rsi)).map BitVec.toNat).foldl
      (step (pack (wordsAt (pushed s).mem (s.regs.get .rdi)))) 0

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem round_result (s : Cpu) (base : Word) (can : Inputs s base) :
    AccumulatorResult s (execute (roundSequence 28 roundPlan) (execute entry s)) base := by
  let ready := execute entry s
  let out := execute (roundSequence 28 roundPlan) ready
  let left := pack (wordsAt (pushed s).mem (s.regs.get .rdi))
  let right := (wordsAt (pushed s).mem (s.regs.get .rsi)).map BitVec.toNat
  have init : EntryResult s ready := entry_effect s can.live
  have pc0 : ready.rip = base + BitVec.ofNat 64 28 := by rw [init.pc, can.entry]
  have table : constantWord ready base = constantWord (pushed s) base := by
    funext off
    simp only [constantWord, init.memory]
  have inverse : constantWord ready base 32 = BitVec.ofNat 64 negInverse := by rw [table]; exact can.inverse
  have pool : pack (correctionConstants ready base) = modulus := by
    simpa only [correctionConstants, table] using can.pool
  have before : accumulation ready [] := init.zero
  obtain ⟨computed, frame⟩ := rounds_numeric ready base 28 roundPlan [] init.live pc0 (by decide +kernel)
    (by simp) inverse pool before
  have frameMemory : out.mem = (pushed s).mem := frame.memory.trans init.memory
  have inputs : pack (inputWords out) = left := by
    have same : out.regs.get .rdi = ready.regs.get .rdi := frame.kept .rdi (by simp [fixedRegisters])
    rw [input_words, frameMemory, same, init.input]
  have digits : digitsOn ready roundPlan = right := by
    rw [digit_words, init.memory, init.pair]
  have numerical : pack (limbWords out) = right.foldl (step left) 0 := by
    have formula : pack (limbWords out) = ([] ++ digitsOn ready roundPlan).foldl (step (pack (inputWords out))) 0 := computed
    rw [List.nil_append, digits, inputs] at formula
    exact formula
  have rightFits : encoded right < modulus := by
    rw [← pack_eq_encoded]
    exact can.right
  have bound : right.foldl (step left) 0 < 2 * modulus :=
    accumulation_reduced_bound left right rfl (pack_lt _) rightFits
  have fits : pack (limbWords out) < radix := by rw [numerical]; exact bound.trans (by decide +kernel)
  have high := zero_high out fits
  have low : (accumWords out).value = right.foldl (step left) 0 := by
    rw [packed, high] at numerical
    simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] using numerical
  have sp := (frame.kept .rsp (by simp [fixedRegisters])).trans init.stack
  have dst := (frame.kept .rsi (by simp [fixedRegisters])).trans init.output
  have keep14 := (frame.kept .r14 (by simp [fixedRegisters])).trans init.reg14
  have keep15 := (frame.kept .r15 (by simp [fixedRegisters])).trans init.reg15
  have small : (accumWords out).value < 2 * modulus := by rw [low]; exact bound
  exact ⟨small, high, frame.pc, frameMemory, frame.live, sp, dst, keep14, keep15, low⟩

private theorem execute_append (first rest : List Instr) (s : Cpu) :
    execute (first ++ rest) s = execute rest (execute first s) := by
  simp only [execute, List.foldl_append]

private theorem modulus_value (s : Cpu) (base : Word) :
    (modulusWords s base).value = pack (correctionConstants s base) := by
  simp only [modulusWords, modulusAddress, correctionConstants, constantWord, Words.value,
    pack, Nat.mul_zero, Nat.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  ring

def reductionCode : List Instr := exitSubtract ++ exitSelect

private theorem reduction_effect (s : Cpu) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + 947#64) (top : s.regs.get .r12 = 0#64) :
    let reduced := execute reductionCode s
    accumWords reduced = reduceOnce (accumWords s) (modulusWords s base) ∧
      reduced.mem = s.mem ∧ reduced.ms = none ∧ reduced.regs.get .rsp = s.regs.get .rsp ∧
      reduced.regs.get .r14 = s.regs.get .r14 ∧ reduced.regs.get .r15 = s.regs.get .r15 ∧ reduced.regs.get .rsi = s.regs.get .rsi := by
  let diff := execute exitSubtract s
  let answer := subLimbs (accumWords s) (modulusWords s base)
  obtain ⟨words, cf, input, mem, live', sp, r14, r15, resultPtr⟩ := difference_effect s base live pc top
  obtain ⟨picked, mem', live'', sp', r14', r15', resultPtr'⟩ := select_effect diff live'
  have label : diff.flags.cf = answer.2 := cf
  have orig : accumWords diff = accumWords s := input
  have difference : diffWords diff = answer.1 := words
  change accumWords (execute reductionCode s) = _ ∧ _
  rw [reductionCode, execute_append]
  refine ⟨?_, mem'.trans mem, live'', sp'.trans sp, r14'.trans r14, r15'.trans r15, resultPtr'.trans resultPtr⟩
  change accumWords (execute exitSelect diff) = (if diff.flags.cf then accumWords diff else diffWords diff) at picked
  rw [label, orig, difference] at picked
  exact picked

theorem numeric_result (s : Cpu) (base : Word) (can : Inputs s base) :
    let out := execute reductionCode (execute (roundSequence 28 roundPlan) (execute entry s))
    (accumWords out).value = referenceValue (pack (wordsAt (pushed s).mem (s.regs.get .rdi)))
      (pack (wordsAt (pushed s).mem (s.regs.get .rsi))) ∧
      out.mem = (pushed s).mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
      out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15 ∧ out.regs.get .rsi = s.regs.get .rdx := by
  let wide := execute (roundSequence 28 roundPlan) (execute entry s)
  let reduced := execute reductionCode wide
  have rounds : AccumulatorResult s wide base := round_result s base can
  obtain ⟨result, memory, live, stack, r14, r15, resultPtr⟩ := reduction_effect wide base rounds.live rounds.pc rounds.high
  refine ⟨?_, memory.trans rounds.memory, live, stack.trans rounds.stack, r14.trans rounds.reg14, r15.trans rounds.reg15, resultPtr.trans rounds.output⟩
  have constant : correctionConstants wide base = correctionConstants (pushed s) base := by
    simp only [correctionConstants, constantWord, rounds.memory]
  have p : (modulusWords wide base).value = modulus := by rw [modulus_value, constant, can.pool]
  let left := pack (wordsAt (pushed s).mem (s.regs.get .rdi))
  let right := wordsAt (pushed s).mem (s.regs.get .rsi)
  have reducedNumber := reduce left (right.map BitVec.toNat) rfl (pack_lt _)
    (show encoded (right.map BitVec.toNat) < modulus from by rw [← pack_eq_encoded]; exact can.right)
  change (accumWords reduced).value = referenceValue left (pack right)
  rw [show accumWords reduced = _ from result, reduceOnce_value, rounds.value, p, pack_eq_encoded right]
  exact reducedNumber

end Crypto.Kzg.FrMul.X86_64
