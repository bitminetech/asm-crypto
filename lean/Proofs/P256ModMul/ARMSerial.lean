import Proofs.P256ModMul.ARMEntry
import Proofs.P256ModMul.ARMExit

namespace Crypto.P256.ModMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Kzg.FrMul (pack encoded pack_eq_encoded)
open Crypto.Kzg.FrMul.ARM64 (readWords)
open EthLib.Base.ByteOrder (ofLE toLE)

def offsets : List Word := [0#64, 8#64, 16#64, 24#64]

structure Operands (s : Arm64.State) : Prop where
  left : ReadBlock s.mem (s.readReg64 .x1)
  right : ReadBlock s.mem (s.readReg64 .x2)
  constants : ReadBlock s.mem (s.readReg64 .x3)
  inverseRead : s.mem.canRead (s.readReg64 .x3 + 32#64) 8 = true
  inverseValid : Modulus (readLimbs s.mem (s.readReg64 .x3)).value (inverse s)
  output : WriteBlock s.mem (s.readReg64 .x0)
  leftReduced : (readLimbs s.mem (s.readReg64 .x1)).value < (readLimbs s.mem (s.readReg64 .x3)).value
  rightReduced : (readLimbs s.mem (s.readReg64 .x2)).value < (readLimbs s.mem (s.readReg64 .x3)).value

private theorem readWords_value (m : Arm64.Memory) (p : Word) :
    pack (readWords m p) = (readLimbs m p).value := by
  simp only [readWords, readLimbs, pack, Words.value, Nat.mul_zero, Nat.add_zero]
  ring

private theorem readModulus_value (s : Arm64.State) :
    modulus s = (readLimbs s.mem (s.readReg64 .x3)).value := readWords_value _ _

private theorem digitReads_of_block (s : Arm64.State) (read : ReadBlock s.mem (s.readReg64 .x2)) :
    digitReads s offsets := by
  intro off member
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simpa using read.first
  · exact read.second
  · exact read.third
  · exact read.fourth

private theorem right_value (s : Arm64.State) :
    encoded (inputDigits s offsets) = (readLimbs s.mem (s.readReg64 .x2)).value := by
  have digits : inputDigits s offsets = (readWords s.mem (s.readReg64 .x2)).map BitVec.toNat := by
    simp only [inputDigits, digitAt, offsets, readWords, List.map_cons, List.map_nil, BitVec.add_zero]
  rw [digits, ← pack_eq_encoded]
  exact readWords_value _ _

private theorem packed_accumulator (s : Arm64.State) :
    pack (lowAccumulator s) = wideValue (currentWords s) (s.readReg64 .x12) := by
  simp only [lowAccumulator, currentWords, wideValue, pack, Words.value, Nat.mul_zero, Nat.add_zero]
  ring

private theorem rounds_shape (s : Arm64.State) :
    runDecoded code s = runDecoded exit (runDecoded (roundsCode offsets) (runDecoded entry s)) := by
  have bookends : code = (entry ++ roundsCode offsets) ++ exit := by rfl
  simp only [bookends, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem serial_effect (s : Arm64.State) (can : Operands s) :
    let done := runDecoded code s
    ∃ output : Words, done.mem = writeLimbs s.mem (s.readReg64 .x0) output ∧
      toLE 32 output.value = referenceBytes (toLE 32 (readLimbs s.mem (s.readReg64 .x3)).value)
        (toLE 32 (readLimbs s.mem (s.readReg64 .x1)).value) (toLE 32 (readLimbs s.mem (s.readReg64 .x2)).value) ∧
      done.pc = s.readReg64 .lr ∧ done.status = s.status := by
  let ready := runDecoded entry s
  let acc := runDecoded (roundsCode offsets) ready
  let m := (readLimbs s.mem (s.readReg64 .x3)).value
  let left := (readLimbs s.mem (s.readReg64 .x1)).value
  let rightDigits := inputDigits s offsets
  have start := entry_effect s can.left
  have right : ReadBlock ready.mem (ready.readReg64 .x2) := by rw [start.memory, start.right]; exact can.right
  have readTable : ReadBlock ready.mem (ready.readReg64 .x3) := by rw [start.memory, start.table]; exact can.constants
  have m_at : modulus ready = m := by rw [readModulus_value, start.memory, start.table]
  have i_at : inverse ready = inverse s := by unfold inverse; rw [start.memory, start.table]
  have valid : Constants ready := by
    refine ⟨⟨readTable.first, readTable.second, readTable.third, readTable.fourth⟩, ?_, ?_⟩
    · rw [start.memory, start.table]; exact can.inverseRead
    · rw [m_at, i_at]; exact can.inverseValid
  have zero : accumulatorAfter ready [] := by unfold accumulatorAfter; rw [start.zero]; rfl
  obtain ⟨value, frame⟩ := rounds_numeric ready offsets [] (by simp) (digitReads_of_block ready right) valid zero
  have a : pack (multiplicand ready) = left := by rw [start.input]; exact readWords_value _ _
  have b : inputDigits ready offsets = rightDigits := by
    have same : digitAt ready = digitAt s := by
      funext off
      change (ready.mem.read64 (ready.readReg64 .x2 + off)).toNat = _
      rw [show ready.mem = s.mem from start.memory, show ready.readReg64 .x2 = s.readReg64 .x2 from start.right]
      rfl
    simp only [inputDigits, same, rightDigits]
  have accumulation : wideValue (currentWords acc) (acc.readReg64 .x12) =
      rightDigits.foldl (step m (inverse s) left) 0 := by
    unfold accumulatorAfter at value
    simpa only [List.nil_append, frame.modulus, frame.inverse, frame.left, a, b, m_at, i_at, packed_accumulator] using value
  have rightLength : rightDigits.length = 4 := rfl
  have leftBound : left < radix := (readLimbs s.mem (s.readReg64 .x1)).value_lt
  have rightBound : encoded rightDigits < m := by rw [right_value]; exact can.rightReduced
  have fits : wideValue (currentWords acc) (acc.readReg64 .x12) < 2 * m := by
    rw [accumulation]
    exact accumulation_reduced_bound _ _ _ can.inverseValid _ rightLength leftBound rightBound
  have mem := frame.memory.trans start.memory
  have target := frame.output.trans start.destination
  have table := frame.table.trans start.table
  have finalModulus : (readLimbs acc.mem (acc.readReg64 .x3)).value = m := by rw [mem, table]
  have finalRead : ReadBlock acc.mem (acc.readReg64 .x3) := by rw [mem, table]; exact can.constants
  have finalWrite : WriteBlock acc.mem (acc.readReg64 .x0) := by rw [mem, target]; exact can.output
  obtain ⟨written, pc, _, status⟩ := exit_serial acc finalRead finalWrite
  let output := reduceWide (currentWords acc) (readLimbs acc.mem (acc.readReg64 .x3)) (acc.readReg64 .x12)
  have valueOut : output.value = referenceValue m left (readLimbs s.mem (s.readReg64 .x2)).value := by
    have enough : wideValue (currentWords acc) (acc.readReg64 .x12) <
        2 * (readLimbs acc.mem (acc.readReg64 .x3)).value := by rw [finalModulus]; exact fits
    change (reduceWide _ _ _).value = _
    rw [reduceWide_value _ _ _ enough, accumulation, finalModulus]
    simpa only [right_value, rightDigits] using
      reduce m (inverse s) left can.inverseValid rightDigits rightLength leftBound rightBound
  have decode (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  rw [rounds_shape]
  refine ⟨output, ?_, ?_, pc.trans (frame.link.trans start.link), status.trans (frame.status.trans start.status)⟩
  · refine written.trans ?_
    change writeLimbs acc.mem (acc.readReg64 .x0) output = _
    exact congrArg₂ (fun m p => writeLimbs m p output) mem target
  · rw [valueOut, referenceBytes, decode, decode, decode]

end Crypto.P256.ModMul.ARM64
