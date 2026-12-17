import Proofs.KzgFk20.ARMLinearArgs
import Proofs.KzgFk20.Headers

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported

open Crypto.Kzg.Fk20.Image

theorem shiftStart_effect (s : State) :
    let u := runDecoded shiftStart s
    u.pc = s.pc + 12#64 ∧
    u.mem = s.mem ∧
    u.sp = s.sp ∧
    u.status = s.status ∧
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x21 + 524288#64 ∧
    u.readReg64 .x25 = 1#64 := by
  simp (config := {decide := true}) [shiftStart_bytes,shiftStartOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

theorem padStart_effect (s : State) :
    let u := runDecoded padStart s
    u.pc = s.pc + 4#64 ∧
    u.mem = s.mem ∧
    u.sp = s.sp ∧
    u.status = s.status ∧
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = 63#64 := by
  simp (config := {decide := true}) [padStart_bytes,padStartOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

theorem proofStart_effect (s : State) :
    let u := runDecoded proofStart s
    u.pc = s.pc + 4#64 ∧
    u.mem = s.mem ∧
    u.sp = s.sp ∧
    u.status = s.status ∧
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = 0#64 := by
  simp (config := {decide := true}) [proofStart_bytes,proofStartOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

theorem rootsArgs_effect (s : State) :
    let u := runDecoded rootsArgs s
    u.readReg64 .x0 = s.pc + BitVec.ofInt 64 (arm64OrderDelta - 280) ∧
    u.readReg64 .x1 = s.readReg64 .x21 + 542720#64 ∧
    u.pc = s.pc + 16#64 ∧
    u.mem = s.mem ∧
    u.sp = s.sp ∧
    u.status = s.status ∧
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = s.readReg64 .x25 := by
  simp (config := {decide := true}) [rootsArgs_bytes,rootsArgsOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

theorem fftArgs_effect (s : State) :
    let u := runDecoded fftArgs s
    u.readReg64 .x0 = s.readReg64 .x24 ∧
    u.readReg64 .x1 = s.pc + BitVec.ofInt 64 (arm64CountDelta - 300) ∧
    u.readReg64 .x2 = s.readReg64 .x21 + 542720#64 ∧
    u.pc = s.pc + 16#64 ∧
    u.mem = s.mem ∧
    u.sp = s.sp ∧
    u.status = s.status ∧
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = s.readReg64 .x25 := by
  simp (config := {decide := true}) [fftArgs_bytes,fftArgsOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

theorem reversalArgs_effect (s : State) :
    let u := runDecoded reversalArgs s
    u.readReg64 .x0 = s.readReg64 .x24 ∧
    u.readReg64 .x1 = s.pc + BitVec.ofInt 64 (arm64CountDelta - 320) ∧
    u.readReg64 .x2 = s.pc + BitVec.ofInt 64 (arm64StrideDelta - 320) ∧
    u.pc = s.pc + 12#64 ∧
    u.mem = s.mem ∧
    u.sp = s.sp ∧
    u.status = s.status ∧
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = s.readReg64 .x25 := by
  simp (config := {decide := true}) [reversalArgs_bytes,reversalArgsOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

theorem compressArgs_effect (s : State) :
    let u := runDecoded compressArgs s
    u.readReg64 .x0 = s.readReg64 .x24 + s.readReg64 .x25 * 144#64 ∧
    u.readReg64 .x1 = s.readReg64 .x23 + s.readReg64 .x25 * 48#64 ∧
    u.pc = s.pc + 16#64 ∧
    u.mem = s.mem ∧
    u.sp = s.sp ∧
    u.status = s.status ∧
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = s.readReg64 .x25 := by
  simp (config := {decide := true}) [compressArgs_bytes,compressArgsOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.Fk20.ARM64
