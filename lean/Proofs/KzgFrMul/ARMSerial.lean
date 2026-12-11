import Proofs.KzgFrMul.ARMEntry
import Proofs.KzgFrMul.ARMExit
import Proofs.KzgFrSub.Limbs

namespace Crypto.Kzg.FrMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords modulus_words_value)
open EthLib.Base.ByteOrder (ofLE toLE)

def offsets : List Word := [0#64, 8#64, 16#64, 24#64]

def constantAddr (s : Arm64.State) : Word := s.pc + BitVec.ofNat 64 arm64ModulusOffset

structure Operands (s : Arm64.State) : Prop where
  left : ReadBlock s.mem (s.readReg64 .x0)
  right : ReadBlock s.mem (s.readReg64 .x1)
  constants : ReadBlock s.mem (constantAddr s)
  constantValue : readLimbs s.mem (constantAddr s) = modulusWords
  inverseRead : s.mem.canRead (constantAddr s + 32#64) 8 = true
  inverse : s.mem.read64 (constantAddr s + 32#64) = BitVec.ofNat 64 negInverse
  output : WriteBlock s.mem (s.readReg64 .x2)
  reduced : (readLimbs s.mem (s.readReg64 .x1)).value < modulus

private theorem readWords_value (m : Arm64.Memory) (p : Word) :
    pack (readWords m p) = (readLimbs m p).value := by
  simp only [readWords, readLimbs, pack, Words.value, Nat.mul_zero, Nat.add_zero]
  ring

private theorem digitReads_of_block (s : Arm64.State) (read : ReadBlock s.mem (s.readReg64 .x1)) :
    digitReads s offsets := by
  intro off member
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simpa using read.first
  · exact read.second
  · exact read.third
  · exact read.fourth

private theorem right_value (s : Arm64.State) :
    encoded (digitsOn s offsets) = (readLimbs s.mem (s.readReg64 .x1)).value := by
  have digits : digitsOn s offsets = (readWords s.mem (s.readReg64 .x1)).map BitVec.toNat := by
    simp only [digitsOn, digitAt, offsets, readWords, List.map_cons, List.map_nil, BitVec.add_zero]
  rw [digits, ← pack_eq_encoded]
  exact readWords_value _ _

private theorem packed_accumulator (s : Arm64.State) :
    pack (lowAccumulator s) = (currentWords s).value + radix * (s.readReg64 .x11).toNat := by
  simp only [lowAccumulator, currentWords, pack, Words.value, Nat.mul_zero, Nat.add_zero]
  ring

private theorem sum_fit (s : Arm64.State) (fits : pack (lowAccumulator s) < radix) :
    s.readReg64 .x11 = 0 := by
  rw [packed_accumulator] at fits
  have highZero : (s.readReg64 .x11).toNat = 0 := by
    by_contra h
    have lower := Nat.mul_le_mul_left radix (show 1 ≤ (s.readReg64 .x11).toNat by omega)
    simp only [Nat.mul_one] at lower
    omega
  exact BitVec.eq_of_toNat_eq highZero

private theorem rounds_shape (s : Arm64.State) :
    runDecoded code s = runDecoded exit (runDecoded (roundsCode offsets) (runDecoded entry s)) := by
  have bookends : code = (entry ++ roundsCode offsets) ++ exit := by rfl
  simp only [bookends, run_append]

attribute [local irreducible] runDecoded

theorem serial_effect (s : Arm64.State) (can : Operands s) :
    let done := runDecoded code s
    ∃ output : Words, done.mem = writeLimbs s.mem (s.readReg64 .x2) output ∧
      toLE 32 output.value = referenceBytes (toLE 32 (readLimbs s.mem (s.readReg64 .x0)).value)
        (toLE 32 (readLimbs s.mem (s.readReg64 .x1)).value) ∧
      done.pc = s.readReg64 .lr ∧ done.status = s.status ∧ done.readReg64 .x0 = 0 := by
  let ready := runDecoded entry s
  let acc := runDecoded (roundsCode offsets) ready
  have start := entry_effect s can.left
  have right : ReadBlock ready.mem (ready.readReg64 .x1) := by rw [start.memory, start.right]; exact can.right
  have readPool : ReadBlock ready.mem (ready.readReg64 .x14) := by
    rw [start.memory, start.table]
    exact can.constants
  have valid : Constants ready := by
    refine ⟨⟨readPool.first, readPool.second, readPool.third, readPool.fourth⟩, ?_, ?_, ?_⟩
    · rw [start.memory, start.table]; exact can.inverseRead
    · rw [start.memory, start.table]; exact can.inverse
    · change pack (tableWords ready) = modulus
      rw [show pack (tableWords ready) = (readLimbs ready.mem (ready.readReg64 .x14)).value from readWords_value _ _,
        start.memory, start.table, ← constantAddr, can.constantValue, modulus_words_value]
  have zero : accumulatorAfter ready [] := by
    unfold accumulatorAfter
    rw [start.zero]
    rfl
  obtain ⟨value, frame⟩ := rounds_numeric ready offsets [] (by simp) (digitReads_of_block ready right) valid zero
  let left := (readLimbs s.mem (s.readReg64 .x0)).value
  let rightDigits := digitsOn s offsets
  have a : pack (multiplicand ready) = left := by rw [start.input]; exact readWords_value _ _
  have b : digitsOn ready offsets = rightDigits := by
    have same : digitAt ready = digitAt s := by
      funext off
      change (ready.mem.read64 (ready.readReg64 .x1 + off)).toNat = _
      rw [show ready.mem = s.mem from start.memory, show ready.readReg64 .x1 = s.readReg64 .x1 from start.right]
      rfl
    simp only [digitsOn, same, rightDigits]
  have accumulation : pack (lowAccumulator acc) = rightDigits.foldl (step left) 0 := by
    unfold accumulatorAfter at value
    simpa only [List.nil_append, frame.left, a, b] using value
  have rightLength : rightDigits.length = 4 := rfl
  have leftBound : left < radix := (readLimbs s.mem (s.readReg64 .x0)).value_lt
  have rightBound : encoded rightDigits < modulus := by rw [right_value]; exact can.reduced
  have fits : pack (lowAccumulator acc) < radix := by
    rw [accumulation]
    exact (accumulation_reduced_bound _ _ rightLength leftBound rightBound).trans (by decide +kernel)
  have high := sum_fit acc fits
  have four : (currentWords acc).value = rightDigits.foldl (step left) 0 := by
    simpa only [packed_accumulator, high, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] using accumulation
  have mem := frame.memory.trans start.memory
  have target := frame.output.trans start.destination
  have table := frame.table.trans start.table
  have finalRead : ReadBlock acc.mem (acc.readReg64 .x14) := by rw [mem, table]; exact can.constants
  have finalWrite : WriteBlock acc.mem (acc.readReg64 .x2) := by rw [mem, target]; exact can.output
  obtain ⟨written, pc, _, status, resultStatus⟩ := exit_serial acc finalRead high finalWrite
  let output := reduceOnce (currentWords acc) (readLimbs acc.mem (acc.readReg64 .x14))
  have valueOut : output.value = referenceValue left (readLimbs s.mem (s.readReg64 .x1)).value := by
    change (reduceOnce _ _).value = _
    rw [reduceOnce_value, four, mem, table, ← constantAddr, can.constantValue, modulus_words_value]
    simpa only [right_value, rightDigits] using reduce left rightDigits rightLength leftBound rightBound
  have decode (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  rw [rounds_shape]
  refine ⟨output, ?_, ?_, pc.trans (frame.link.trans start.link), status.trans (frame.status.trans start.status), resultStatus⟩
  · refine written.trans ?_
    change writeLimbs acc.mem (acc.readReg64 .x2) output = _
    exact congrArg₂ (fun m p => writeLimbs m p output) mem target
  · rw [valueOut, referenceBytes, decode, decode]

end Crypto.Kzg.FrMul.ARM64
