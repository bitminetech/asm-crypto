import Proofs.KzgG1Lincomb.ARMArgs
import Proofs.KzgG1Lincomb.ARMCopyWord

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
variable {s t : Arm64.State}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem initStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents initStart s = decodedEvents initStart t ∧ (decodedEvents initStart s).length = 3 := by
  simp (config := {decide := true}) [initStart_bytes,initStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem initGuard_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded initGuard s).pc = (runDecoded initGuard t).pc) :
    decodedEvents initGuard s = decodedEvents initGuard t ∧ (decodedEvents initGuard s).length = 1 := by
  simp (config := {decide := true}) [initGuard_bytes,initGuardOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem convertStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents convertStart s = decodedEvents convertStart t ∧ (decodedEvents convertStart s).length = 1 := by
  simp (config := {decide := true}) [convertStart_bytes,convertStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem convertArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents convertArgs s = decodedEvents convertArgs t ∧ (decodedEvents convertArgs s).length = 2 := by
  simp (config := {decide := true}) [convertArgs_bytes,convertArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem convertNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded convertNext s).pc = (runDecoded convertNext t).pc) :
    decodedEvents convertNext s = decodedEvents convertNext t ∧ (decodedEvents convertNext s).length = 3 := by
  simp (config := {decide := true}) [convertNext_bytes,convertNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem scanStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents scanStart s = decodedEvents scanStart t ∧ (decodedEvents scanStart s).length = 2 := by
  simp (config := {decide := true}) [scanStart_bytes,scanStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem scanWindow_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents scanWindow s = decodedEvents scanWindow t ∧ (decodedEvents scanWindow s).length = 2 := by
  simp (config := {decide := true}) [scanWindow_bytes,scanWindowOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem scanNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded scanNext s).pc = (runDecoded scanNext t).pc) :
    decodedEvents scanNext s = decodedEvents scanNext t ∧ (decodedEvents scanNext s).length = 3 := by
  simp (config := {decide := true}) [scanNext_bytes,scanNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem scanMore_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded scanMore s).pc = (runDecoded scanMore t).pc) :
    decodedEvents scanMore s = decodedEvents scanMore t ∧ (decodedEvents scanMore s).length = 1 := by
  simp (config := {decide := true}) [scanMore_bytes,scanMoreOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem scanEnd_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents scanEnd s = decodedEvents scanEnd t ∧ (decodedEvents scanEnd s).length = 1 := by
  simp (config := {decide := true}) [scanEnd_bytes,scanEndOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem clearStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents clearStart s = decodedEvents clearStart t ∧ (decodedEvents clearStart s).length = 2 := by
  simp (config := {decide := true}) [clearStart_bytes,clearStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem clearArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents clearArgs s = decodedEvents clearArgs t ∧ (decodedEvents clearArgs s).length = 3 := by
  simp (config := {decide := true}) [clearArgs_bytes,clearArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem clearNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded clearNext s).pc = (runDecoded clearNext t).pc) :
    decodedEvents clearNext s = decodedEvents clearNext t ∧ (decodedEvents clearNext s).length = 3 := by
  simp (config := {decide := true}) [clearNext_bytes,clearNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem bucketStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents bucketStart s = decodedEvents bucketStart t ∧ (decodedEvents bucketStart s).length = 1 := by
  simp (config := {decide := true}) [bucketStart_bytes,bucketStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem bucketArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents bucketArgs s = decodedEvents bucketArgs t ∧ (decodedEvents bucketArgs s).length = 5 := by
  simp (config := {decide := true}) [bucketArgs_bytes,bucketArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem bucketCopy_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents bucketCopy s = decodedEvents bucketCopy t ∧ (decodedEvents bucketCopy s).length = 1 := by
  simp (config := {decide := true}) [bucketCopy_bytes,bucketCopyOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem bucketNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded bucketNext s).pc = (runDecoded bucketNext t).pc) :
    decodedEvents bucketNext s = decodedEvents bucketNext t ∧ (decodedEvents bucketNext s).length = 3 := by
  simp (config := {decide := true}) [bucketNext_bytes,bucketNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem runningStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents runningStart s = decodedEvents runningStart t ∧ (decodedEvents runningStart s).length = 1 := by
  simp (config := {decide := true}) [runningStart_bytes,runningStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem runningArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents runningArgs s = decodedEvents runningArgs t ∧ (decodedEvents runningArgs s).length = 5 := by
  simp (config := {decide := true}) [runningArgs_bytes,runningArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem partialArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents partialArgs s = decodedEvents partialArgs t ∧ (decodedEvents partialArgs s).length = 4 := by
  simp (config := {decide := true}) [partialArgs_bytes,partialArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem runningNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded runningNext s).pc = (runDecoded runningNext t).pc) :
    decodedEvents runningNext s = decodedEvents runningNext t ∧ (decodedEvents runningNext s).length = 2 := by
  simp (config := {decide := true}) [runningNext_bytes,runningNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem totalArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents totalArgs s = decodedEvents totalArgs t ∧ (decodedEvents totalArgs s).length = 4 := by
  simp (config := {decide := true}) [totalArgs_bytes,totalArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem totalGuard_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded totalGuard s).pc = (runDecoded totalGuard t).pc) :
    decodedEvents totalGuard s = decodedEvents totalGuard t ∧ (decodedEvents totalGuard s).length = 1 := by
  simp (config := {decide := true}) [totalGuard_bytes,totalGuardOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem twiceStart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents twiceStart s = decodedEvents twiceStart t ∧ (decodedEvents twiceStart s).length = 2 := by
  simp (config := {decide := true}) [twiceStart_bytes,twiceStartOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem twiceArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents twiceArgs s = decodedEvents twiceArgs t ∧ (decodedEvents twiceArgs s).length = 4 := by
  simp (config := {decide := true}) [twiceArgs_bytes,twiceArgsOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem twiceNext_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dest : (runDecoded twiceNext s).pc = (runDecoded twiceNext t).pc) :
    decodedEvents twiceNext s = decodedEvents twiceNext t ∧ (decodedEvents twiceNext s).length = 2 := by
  simp (config := {decide := true}) [twiceNext_bytes,twiceNextOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,runDecoded,State.setPState] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

theorem restart_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents restart s = decodedEvents restart t ∧ (decodedEvents restart s).length = 1 := by
  have go (d : BitVec 64) :
      decodedEvents [.b d] s = decodedEvents [.b d] t ∧ (decodedEvents [.b d] s).length = 1 := by
    simp [pc,sp,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,State.setPC]
  rw [restart_bytes]
  exact go _


theorem success_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents success s = decodedEvents success t ∧ (decodedEvents success s).length = 1 := by
  simp (config := {decide := true}) [success_bytes,successOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

#print axioms bucketArgs_public
end Crypto.Kzg.G1Lincomb.ARM64
