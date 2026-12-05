import Proofs.BlsFp2Mul.ARMPrepareCross
import Proofs.BlsFp2Mul.ARMProduct

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (writeWords)

def firstTerm : List Arm64.Instr := (firstOperands ++ productCode) ++ stackStoreWide 0

def secondTerm : List Arm64.Instr := (secondOperands ++ productCode) ++ stackStoreWide 96

structure WrittenTerm (s t : Arm64.State) (a b : Word) (off value : Nat) where
  words : Nat → Word
  memory : t.mem = writeWords s.mem (s.sp + BitVec.ofNat 64 off) words 12
  result : pack (readWords t.mem (t.sp + BitVec.ofNat 64 off) 12) = value
  stack : t.sp = s.sp
  running : t.status = s.status
  destination : t.readReg64 .x0 = s.readReg64 .x0
  left : t.readReg64 .x26 = a
  right : t.readReg64 .x28 = b
  link : t.readReg64 .lr = s.readReg64 .lr

attribute [local irreducible] runDecoded

theorem first_term (s : Arm64.State) (align : s.sp &&& 15#64 = 0#64)
    (a : ReadWords s.mem (s.readReg64 .x1) 6) (b : ReadWords s.mem (s.readReg64 .x2) 6)
    (scratch : WriteWords s.mem s.sp 12) :
    Nonempty (WrittenTerm s (runDecoded firstTerm s) (s.readReg64 .x1) (s.readReg64 .x2) 0
      (pack (readWords s.mem (s.readReg64 .x1) 6) * pack (readWords s.mem (s.readReg64 .x2) 6))) := by
  let inputs := runDecoded firstOperands s
  let product := runDecoded productCode inputs
  let out := runDecoded (stackStoreWide 0) product
  obtain ⟨left, source, aSaved, bSaved, before⟩ := load_first s a
  have bRead : ReadWords inputs.mem (inputs.readReg64 .x25) 6 := by
    change ReadWords (runDecoded firstOperands s).mem ((runDecoded firstOperands s).readReg64 .x25) 6
    rw [before.memory, source]
    exact b
  obtain ⟨value, after⟩ := product_value inputs (readWords_grants_from_table bRead)
  have all := before.trans after.toStable
  have tempWrite : WriteWords product.mem (product.sp + BitVec.ofNat 64 0) 12 := by
    change WriteWords (runDecoded productCode inputs).mem ((runDecoded productCode inputs).sp + _) 12
    simpa [all.memory, all.stack] using scratch
  obtain ⟨store, final⟩ := store_wide product 0 (all.stack ▸ align) tempWrite
  have nativeWords : rightWords inputs = readWords s.mem (s.readReg64 .x2) 6 := by
    have base : inputs.readReg64 .x25 = s.readReg64 .x2 := source
    have mem : inputs.mem = s.mem := before.memory
    simp [rightWords, digit, readWords, range_six, base, mem]
  have writeFrame : out.mem = writeWords s.mem (s.sp + BitVec.ofNat 64 0) (atLane product 0) 12 := by
    rw [store, all.memory, all.stack]
  have stackFrame := final.stack.trans all.stack
  rw [firstTerm, run_append, run_append]
  refine ⟨⟨atLane product 0, writeFrame, ?_, stackFrame, final.status.trans all.status, ?_, ?_, ?_, ?_⟩⟩
  · change pack (readWords out.mem (out.sp + BitVec.ofNat 64 0) 12) = _
    rw [writeFrame, stackFrame, readWords_written _ _ _ _ (by decide), (read_at_lane product).1]
    exact value.trans (by rw [nativeWords]; exact congrArg (fun w => pack w * pack (readWords s.mem (s.readReg64 .x2) 6)) left)
  all_goals
    change out.readReg64 (.gpr _) = _
    have same (r : BitVec 5) : out.readReg64 (.gpr r) = product.readReg64 (.gpr r) := by
      have kept : out.regs = product.regs := final.regs
      simp only [Arm64.State.readReg64, kept]
    rw [same]
  · exact all.destination
  · exact after.inputA.trans aSaved
  · exact after.inputB.trans bSaved
  · exact all.link

theorem second_term (s : Arm64.State) (align : s.sp &&& 15#64 = 0#64)
    (a : ReadWords s.mem (s.readReg64 .x26 + 48#64) 6) (b : ReadWords s.mem (s.readReg64 .x28 + 48#64) 6)
    (scratch : WriteWords s.mem (s.sp + 96#64) 12) :
    Nonempty (WrittenTerm s (runDecoded secondTerm s) (s.readReg64 .x26) (s.readReg64 .x28) 96
      (pack (readWords s.mem (s.readReg64 .x26 + 48#64) 6) * pack (readWords s.mem (s.readReg64 .x28 + 48#64) 6))) := by
  let inputs := runDecoded secondOperands s
  let product := runDecoded productCode inputs
  let out := runDecoded (stackStoreWide 96) product
  obtain ⟨left, source, before⟩ := load_second s a
  have bRead : ReadWords inputs.mem (inputs.readReg64 .x25) 6 := by
    change ReadWords (runDecoded secondOperands s).mem ((runDecoded secondOperands s).readReg64 .x25) 6
    rw [before.memory, source]
    exact b
  obtain ⟨value, after⟩ := product_value inputs (readWords_grants_from_table bRead)
  have all := before.toStable.trans after.toStable
  have tempWrite : WriteWords product.mem (product.sp + BitVec.ofNat 64 96) 12 := by
    change WriteWords (runDecoded productCode inputs).mem ((runDecoded productCode inputs).sp + _) 12
    simpa only [all.memory, all.stack] using scratch
  obtain ⟨store, final⟩ := store_wide product 96 (all.stack ▸ align) tempWrite
  have nativeWords : rightWords inputs = readWords s.mem (s.readReg64 .x28 + 48#64) 6 := by
    have base : inputs.readReg64 .x25 = s.readReg64 .x28 + 48#64 := source
    have mem : inputs.mem = s.mem := before.memory
    simp [rightWords, digit, readWords, range_six, base, mem]
  have writeFrame : out.mem = writeWords s.mem (s.sp + BitVec.ofNat 64 96) (atLane product 0) 12 := by
    rw [store, all.memory, all.stack]
  have stackFrame := final.stack.trans all.stack
  rw [secondTerm, run_append, run_append]
  refine ⟨⟨atLane product 0, writeFrame, ?_, stackFrame, final.status.trans all.status, ?_, ?_, ?_, ?_⟩⟩
  · change pack (readWords out.mem (out.sp + BitVec.ofNat 64 96) 12) = _
    rw [writeFrame, stackFrame, readWords_written _ _ _ _ (by decide), (read_at_lane product).1]
    exact value.trans (by rw [nativeWords]; exact congrArg (fun w => pack w * pack (readWords s.mem (s.readReg64 .x28 + 48#64) 6)) left)
  all_goals
    change out.readReg64 (.gpr _) = _
    have same (r : BitVec 5) : out.readReg64 (.gpr r) = product.readReg64 (.gpr r) := by
      have kept : out.regs = product.regs := final.regs
      simp only [Arm64.State.readReg64, kept]
    rw [same]
  · exact all.destination
  · exact after.inputA.trans before.left
  · exact after.inputB.trans before.right
  · exact all.link

end Crypto.BlsFp2Mul.ARM64
