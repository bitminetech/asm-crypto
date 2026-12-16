import Proofs.KzgFft.ARMIndices

namespace Crypto.Kzg.Fft.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

def Control (s t : State) (offset depth stride cursor : BitVec 64) : Prop :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.pc = s.pc + offset ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = depth ∧
  t.readReg64 .x24 = stride ∧
  t.readReg64 .x25 = cursor ∧
  t.readReg64 .x26 = s.readReg64 .x26 ∧
  t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x28 = s.readReg64 .x28 ∧
  t.readReg64 .x29 = s.readReg64 .x29 ∧
  t.readReg64 .x30 = s.readReg64 .x30

theorem start_effect (s : State) :
    Control s (runDecoded start s) 8#64
      (0#64) (s.readReg64 .x20 >>> 1) (s.readReg64 .x25) := by
  simp (config := {decide := true}) [Control,start_bytes,startOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]

theorem stageGuard_effect (s : State) :
    Control s (runDecoded stageGuard s) (if s.readReg64 .x24 = 0#64 then 172#64 else 4#64)
      (s.readReg64 .x23) (s.readReg64 .x24) (s.readReg64 .x25) := by
  simp (config := {decide := true}) [Control,stageGuard_bytes,stageGuardOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem reset_effect (s : State) :
    Control s (runDecoded reset s) 4#64
      (s.readReg64 .x23) (s.readReg64 .x24) (0#64) := by
  simp (config := {decide := true}) [Control,reset_bytes,resetOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]

theorem pairNext_effect (s : State) :
    Control s (runDecoded pairNext s) (if s.readReg64 .x25 + 1#64 < (s.readReg64 .x20 >>> 1) then (-140#64) else 12#64)
      (s.readReg64 .x23) (s.readReg64 .x24) (s.readReg64 .x25 + 1#64) := by
  simp (config := {decide := true}) [Control,pairNext_bytes,pairNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem stageNext_effect (s : State) :
    Control s (runDecoded stageNext s) (-160#64)
      (s.readReg64 .x23 + 1#64) (s.readReg64 .x24 >>> 1) (s.readReg64 .x25) := by
  simp (config := {decide := true}) [Control,stageNext_bytes,stageNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]

theorem inverseGuard_effect (s : State) :
    Control s (runDecoded inverseGuard s) (if s.readReg64 .x22 = 0#64 then 96#64 else 4#64)
      (s.readReg64 .x23) (s.readReg64 .x24) (s.readReg64 .x25) := by
  simp (config := {decide := true}) [Control,inverseGuard_bytes,inverseGuardOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scaleStart_effect (s : State) :
    Control s (runDecoded scaleStart s) 4#64
      (s.readReg64 .x23) (s.readReg64 .x24) (0#64) := by
  simp (config := {decide := true}) [Control,scaleStart_bytes,scaleStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]

theorem scaleNext_effect (s : State) :
    Control s (runDecoded scaleNext s) (if s.readReg64 .x25 + 1#64 < s.readReg64 .x20 then (-36#64) else 12#64)
      (s.readReg64 .x23) (s.readReg64 .x24) (s.readReg64 .x25 + 1#64) := by
  simp (config := {decide := true}) [Control,scaleNext_bytes,scaleNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

end Crypto.Kzg.Fft.ARM64
