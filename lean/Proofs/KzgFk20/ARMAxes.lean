import Proofs.KzgFk20.ARMPadWord
import Proofs.KzgFk20.ARMLinearArgs
import Proofs.KzgFk20.Headers

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported

open Crypto.Kzg.Fk20.Image

theorem firstAxis_effect (s : State) :
    let u := runDecoded firstAxis s
    u.readReg64 .x11 = s.pc + 6132#64 ∧
    u.readReg64 .x12 = (s.readReg64 .x24 + s.readReg64 .x25 * 144#64) + 0#64 ∧
    u.readReg64 .x13 = (s.readReg64 .x24 + s.readReg64 .x25 * 144#64) ∧
    u.pc = s.pc + 20#64 ∧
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
  simp (config := {decide := true}) [firstAxis,padOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl


theorem secondAxis_effect (s : State) :
    let u := runDecoded secondAxis s
    u.readReg64 .x11 = s.pc + 6088#64 ∧
    u.readReg64 .x12 = s.readReg64 .x13 + 48#64 ∧
    u.readReg64 .x13 = s.readReg64 .x13 ∧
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
  simp (config := {decide := true}) [secondAxis,padOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl


theorem lastAxis_effect (s : State) :
    let u := runDecoded lastAxis s
    u.readReg64 .x11 = s.readReg64 .x11 ∧
    u.readReg64 .x12 = s.readReg64 .x13 + 96#64 ∧
    u.readReg64 .x13 = s.readReg64 .x13 ∧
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
    u.readReg64 .x25 = s.readReg64 .x25 := by
  simp (config := {decide := true}) [lastAxis,padOps,arm64CountDelta,arm64StrideDelta,arm64OrderDelta,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl



end Crypto.Kzg.Fk20.ARM64
