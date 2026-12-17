import Proofs.KzgFk20.ARMArgs
import Proofs.KzgFk20.ARMControl
import Proofs.KzgFk20.ARMReplay

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
variable {s t : Arm64.State}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)


theorem shiftStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents shiftStart s = decodedEvents shiftStart t ∧ (decodedEvents shiftStart s).length = 3 := by
  simp (config := {decide := true}) [shiftStart_bytes,shiftStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]


theorem padStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents padStart s = decodedEvents padStart t ∧ (decodedEvents padStart s).length = 1 := by
  simp (config := {decide := true}) [padStart_bytes,padStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]


theorem proofStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents proofStart s = decodedEvents proofStart t ∧ (decodedEvents proofStart s).length = 1 := by
  simp (config := {decide := true}) [proofStart_bytes,proofStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]


theorem linearNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded linearNext s).pc = (runDecoded linearNext t).pc) :
    decodedEvents linearNext s = decodedEvents linearNext t ∧ (decodedEvents linearNext s).length = 3 := by
  simp (config := {decide := true}) [linearNext_bytes,linearNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl


theorem padNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded padNext s).pc = (runDecoded padNext t).pc) :
    decodedEvents padNext s = decodedEvents padNext t ∧ (decodedEvents padNext s).length = 3 := by
  simp (config := {decide := true}) [padNext_bytes,padNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl


theorem compressNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded compressNext s).pc = (runDecoded compressNext t).pc) :
    decodedEvents compressNext s = decodedEvents compressNext t ∧ (decodedEvents compressNext s).length = 3 := by
  simp (config := {decide := true}) [compressNext_bytes,compressNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl


theorem rootsArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents rootsArgs s = decodedEvents rootsArgs t ∧ (decodedEvents rootsArgs s).length = 4 := by
  simp (config := {decide := true}) [rootsArgs_bytes,rootsArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]


theorem fftArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents fftArgs s = decodedEvents fftArgs t ∧ (decodedEvents fftArgs s).length = 4 := by
  simp (config := {decide := true}) [fftArgs_bytes,fftArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]


theorem reversalArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents reversalArgs s = decodedEvents reversalArgs t ∧ (decodedEvents reversalArgs s).length = 3 := by
  simp (config := {decide := true}) [reversalArgs_bytes,reversalArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]


theorem compressArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents compressArgs s = decodedEvents compressArgs t ∧ (decodedEvents compressArgs s).length = 4 := by
  simp (config := {decide := true}) [compressArgs_bytes,compressArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]


end Crypto.Kzg.Fk20.ARM64
