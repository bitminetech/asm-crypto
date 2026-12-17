import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.ARMOperations

namespace Crypto.Kzg.G1Lincomb.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 4400000

set_option linter.unusedSimpArgs false

theorem initStart_effect (s : State) :
    let t := runDecoded initStart s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 12#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x1 ∧
    t.readReg64 .x11 = s.pc + 6676#64 ∧
    t.readReg64 .x9 = 0#64 := by
  simp (config := {decide := true}) [initStart_bytes,initStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem clearStart_effect (s : State) :
    let t := runDecoded clearStart s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 8#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = 1#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x11 = s.pc + 6564#64 := by
  simp (config := {decide := true}) [clearStart_bytes,clearStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem clearArgs_effect (s : State) :
    let t := runDecoded clearArgs s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 12#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x11 = s.readReg64 .x11 ∧
    t.readReg64 .x13 = s.readReg64 .x24 * 144#64 + s.readReg64 .x23 ∧
    t.readReg64 .x9 = 0#64 := by
  simp (config := {decide := true}) [clearArgs_bytes,clearArgsOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem convertArgs_effect (s : State) :
    let t := runDecoded convertArgs s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 8#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x0 = s.readReg64 .x27 + (s.readReg64 .x24 <<< 5) ∧
    t.readReg64 .x1 = s.readReg64 .x22 + (s.readReg64 .x24 <<< 5) := by
  simp (config := {decide := true}) [convertArgs_bytes,convertArgsOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem bucketArgs_effect (s : State) :
    let t := runDecoded bucketArgs s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 20#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x10 * 144#64 + s.readReg64 .x23 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x0 = s.readReg64 .x10 * 144#64 + s.readReg64 .x23 ∧
    t.readReg64 .x1 = s.readReg64 .x24 * 144#64 + s.readReg64 .x20 ∧
    t.readReg64 .x2 = s.readReg64 .x23 := by
  simp (config := {decide := true}) [bucketArgs_bytes,bucketArgsOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem runningArgs_effect (s : State) :
    let t := runDecoded runningArgs s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 20#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x27 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x0 = s.readReg64 .x27 ∧
    t.readReg64 .x1 = s.readReg64 .x24 * 144#64 + s.readReg64 .x23 ∧
    t.readReg64 .x2 = s.readReg64 .x23 := by
  simp (config := {decide := true}) [runningArgs_bytes,runningArgsOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem partialArgs_effect (s : State) :
    let t := runDecoded partialArgs s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 16#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x27 + 144#64 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x0 = s.readReg64 .x27 + 144#64 ∧
    t.readReg64 .x1 = s.readReg64 .x27 ∧
    t.readReg64 .x2 = s.readReg64 .x23 := by
  simp (config := {decide := true}) [partialArgs_bytes,partialArgsOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem totalArgs_effect (s : State) :
    let t := runDecoded totalArgs s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 16#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x19 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x0 = s.readReg64 .x19 ∧
    t.readReg64 .x1 = s.readReg64 .x27 + 144#64 ∧
    t.readReg64 .x2 = s.readReg64 .x23 := by
  simp (config := {decide := true}) [totalArgs_bytes,totalArgsOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem twiceArgs_effect (s : State) :
    let t := runDecoded twiceArgs s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 16#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x19 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x0 = s.readReg64 .x19 ∧
    t.readReg64 .x1 = s.readReg64 .x19 ∧
    t.readReg64 .x2 = s.readReg64 .x23 := by
  simp (config := {decide := true}) [twiceArgs_bytes,twiceArgsOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem bucketCopy_effect (s : State) :
    let t := runDecoded bucketCopy s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 4#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x9 = 0#64 := by
  simp (config := {decide := true}) [bucketCopy_bytes,bucketCopyOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> simp only [BitVec.add_comm,BitVec.mul_comm,and_self]

theorem runningCopy_eq : runningCopy = bucketCopy := by rw [runningCopy_bytes,bucketCopy_bytes];rfl
theorem partialCopy_eq : partialCopy = bucketCopy := by rw [partialCopy_bytes,bucketCopy_bytes];rfl
theorem totalCopy_eq : totalCopy = bucketCopy := by rw [totalCopy_bytes,bucketCopy_bytes];rfl
theorem twiceCopy_eq : twiceCopy = bucketCopy := by rw [twiceCopy_bytes,bucketCopy_bytes];rfl
#print axioms bucketArgs_effect
end Crypto.Kzg.G1Lincomb.ARM64
