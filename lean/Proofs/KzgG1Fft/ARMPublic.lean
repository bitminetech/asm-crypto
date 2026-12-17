import Proofs.KzgG1Fft.ARMCalls
import Proofs.KzgG1Fft.ARMCopyWord
import Proofs.KzgG1Fft.ARMIndices

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
variable {s t : Arm64.State}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem start_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents start s = decodedEvents start t ∧ (decodedEvents start s).length = 2 := by
  simp (config := {decide := true}) [start_bytes,startOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem stageGuard_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded stageGuard s).pc = (runDecoded stageGuard t).pc) :
    decodedEvents stageGuard s = decodedEvents stageGuard t ∧ (decodedEvents stageGuard s).length = 1 := by
  simp (config := {decide := true}) [stageGuard_bytes,stageGuardOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem reset_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents reset s = decodedEvents reset t ∧ (decodedEvents reset s).length = 1 := by
  simp (config := {decide := true}) [reset_bytes,resetOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem pairNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded pairNext s).pc = (runDecoded pairNext t).pc) :
    decodedEvents pairNext s = decodedEvents pairNext t ∧ (decodedEvents pairNext s).length = 3 := by
  simp (config := {decide := true}) [pairNext_bytes,pairNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem stageNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents stageNext s = decodedEvents stageNext t ∧ (decodedEvents stageNext s).length = 3 := by
  simp (config := {decide := true}) [stageNext_bytes,stageNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem copyStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents copyStart s = decodedEvents copyStart t ∧ (decodedEvents copyStart s).length = 2 := by
  simp (config := {decide := true}) [copyStart_bytes,copyStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem indices_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents indices s = decodedEvents indices t ∧ (decodedEvents indices s).length = 8 := by
  simp (config := {decide := true}) [indices_bytes,indicesOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

end Crypto.Kzg.G1Fft.ARM64
