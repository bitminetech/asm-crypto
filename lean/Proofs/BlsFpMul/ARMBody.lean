import Proofs.BlsFpMul.ARMEntryBody
import Proofs.BlsFpMul.ARMStackPointer
import Proofs.BlsFpMul.ARMExit

namespace Crypto.BlsFpMul.ARM64

open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords modulusWords_value)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack)

def offsets : List Word := [0, 8, 16, 24, 32, 40]

def body : List Arm64.Instr := entryBody ++ roundsCode offsets ++ exitBody

theorem code_parts : code = enterFrame ++ body ++ leaveFrame := by
  decide +kernel

private theorem digitsAt_eq (s : Arm64.State) :
    digitsOn s offsets = (limbs (tableInput s.mem (s.readReg64 .x2))).map BitVec.toNat := by
  simp [digitsOn, offsets, digitAt, tableInput, Crypto.BlsFpNeg.ARM64.readWords, limbs]

theorem readWords_eq (memory : Arm64.Memory) (base : Word) :
    readWords memory base = limbs (tableInput memory base) := rfl

private theorem acc_shape (s : Arm64.State) :
    lowAccumulator s = limbs (currentWords s) ++ [s.readReg64 .x15] := rfl

private theorem table_eq (s : Arm64.State) :
    tableWords s = limbs (tableInput s.mem (s.readReg64 .x20)) := rfl

attribute [local irreducible] runDecoded roundsCode round entryBody exitBody

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 18000 in
theorem body_serial (s : Arm64.State) (left : TableReads s.mem (s.readReg64 .x1))
    (right : digitReads s offsets)
    (reduced : (tableInput s.mem (s.readReg64 .x2)).value < modulus)
    (constantRead : TableReads s.mem (s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 12)))
    (inverseRead : s.mem.canRead (s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 12) + 48#64) 8 = true)
    (inverse : s.mem.read64 (s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 12) + 48#64) = BitVec.ofNat 64 negInverse)
    (constant : tableInput s.mem (s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 12)) = modulusWords)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded body s
    ∃ result : Words,
      result.value = referenceValue (tableInput s.mem (s.readReg64 .x1)).value
        (tableInput s.mem (s.readReg64 .x2)).value ∧
      out.mem = writeWords s.mem (s.readReg64 .x0) result ∧
      out.readReg64 .lr = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  let first := runDecoded entryBody s
  let last := runDecoded (roundsCode offsets) first
  have ef : EntryFrame s first := entry_effect s left
  have init : accumulatorAfter first [] := by simp [accumulatorAfter, ef.zero, pack]
  have reads : digitReads first offsets := by rw [digitReads, ef.memory, ef.right]; exact right
  have constants : Constants first := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ef.memory, ef.table]; exact constantRead
    · rw [ef.memory, ef.table]; exact inverseRead
    · rw [ef.memory, ef.table]; exact inverse
    · rw [table_eq, ef.memory, ef.table, constant, limbs_value, modulusWords_value]
  obtain ⟨value, frame⟩ := rounds_numeric first offsets [] (by simp) reads constants init
  change RoundFrame first last at frame
  let digits := (limbs (tableInput s.mem (s.readReg64 .x2))).map BitVec.toNat
  have elapsed : pack (lowAccumulator last) =
      digits.foldl (step (tableInput s.mem (s.readReg64 .x1)).value) 0 := by
    change accumulatorAfter last ([] ++ digitsOn first offsets) at value
    simpa only [accumulatorAfter, List.nil_append, digitsAt_eq, ef.memory, ef.right,
      frame.left, ef.input, readWords_eq, limbs_value] using value
  have size : digits.length = 6 := rfl
  have boundLeft : (tableInput s.mem (s.readReg64 .x1)).value < radix := (tableInput _ _).value_lt
  have boundRight : encoded digits < modulus := by rw [encoded_limbs]; exact reduced
  have bounded := accumulation_reduced_bound _ digits size boundLeft boundRight
  have zero := final_high_zero (currentWords last) (last.readReg64 .x15)
    (by rwa [← acc_shape, elapsed])
  have raw : (currentWords last).value =
      digits.foldl (step (tableInput s.mem (s.readReg64 .x1)).value) 0 := by
    rw [acc_shape, zero, Crypto.Kzg.FrMul.pack_append, limbs_value] at elapsed
    simpa [pack] using elapsed
  have readExit : TableReads last.mem (last.readReg64 .x20) := by
    rw [frame.memory, frame.table, ef.memory, ef.table]; exact constantRead
  have matched : tableInput last.mem (last.readReg64 .x20) = modulusWords := by
    rw [frame.memory, frame.table, ef.memory, ef.table]; exact constant
  have writeExit : ∀ i : Fin 6, last.mem.canWrite
      (last.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [frame.memory, frame.output, ef.memory, ef.destination]; exact write
  obtain ⟨memory, link, stack, status⟩ := exit_serial last readExit matched zero writeExit
  simp only [body, run_append]
  refine ⟨reduceOnce (currentWords last), ?_, ?_, link.trans (frame.link.trans ef.link),
    stack.trans ((rounds_sp offsets first).trans ef.stack), status.trans (frame.status.trans ef.status)⟩
  · rw [reduceOnce_value, raw]
    have ref := reduce (tableInput s.mem (s.readReg64 .x1)).value digits size boundLeft boundRight
    have digitValue : encoded digits = (tableInput s.mem (s.readReg64 .x2)).value := encoded_limbs _
    rw [digitValue] at ref
    exact ref
  · rw [memory, frame.memory, ef.memory, frame.output, ef.destination]

end Crypto.BlsFpMul.ARM64
