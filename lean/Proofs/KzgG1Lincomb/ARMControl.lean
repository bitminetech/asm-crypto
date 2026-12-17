import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.ARMOperations

namespace Crypto.Kzg.G1Lincomb.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 4400000

set_option linter.unusedSimpArgs false

theorem initGuard_effect (s : State) :
    let t := runDecoded initGuard s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x21 = 0#64 then 424#64 else 4#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [initGuard_bytes,initGuardOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem convertStart_effect (s : State) :
    let t := runDecoded convertStart s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 4#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = 0#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [convertStart_bytes,convertStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem convertNext_effect (s : State) :
    let t := runDecoded convertNext s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x24 + 1#64 < s.readReg64 .x21 then (-12#64) else 12#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 + 1#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [convertNext_bytes,convertNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanStart_effect (s : State) :
    let t := runDecoded scanStart s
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
    t.readReg64 .x25 = 32#64 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x23 + 36864#64 := by
  simp (config := {decide := true}) [scanStart_bytes,scanStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanWindow_effect (s : State) :
    let t := runDecoded scanWindow s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 8#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = 0#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 + (-1#64) ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  have pred (v : BitVec 64) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v + (-1#64) := by
    rw [← show ~~~(1#64) = 18446744073709551614#64 by decide,addWithCarry64_sub,BitVec.sub_eq_add_neg]
  simp (config := {decide := true}) [scanWindow_bytes,scanWindowOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,pred,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanNext_effect (s : State) :
    let t := runDecoded scanNext s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x24 + 1#64 < s.readReg64 .x21 then (-12#64) else 12#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 + 1#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [scanNext_bytes,scanNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanMore_effect (s : State) :
    let t := runDecoded scanMore s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x25 ≠ 0#64 then (-32#64) else 4#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [scanMore_bytes,scanMoreOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanEnd_effect (s : State) :
    let t := runDecoded scanEnd s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 348#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [scanEnd_bytes,scanEndOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem clearNext_effect (s : State) :
    let t := runDecoded clearNext s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x24 + 1#64 < 258#64 then (-32#64) else 12#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 + 1#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.readReg64 .x11 = s.readReg64 .x11 := by
  have cmp (v : BitVec 64) : (AddWithCarry64 v 18446744073709551357#64 true).2.c = decide (258 ≤ v.toNat) := carry64_sub_ge v 258#64
  simp (config := {decide := true}) [clearNext_bytes,clearNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,cmp,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem bucketStart_effect (s : State) :
    let t := runDecoded bucketStart s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 4#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = 0#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [bucketStart_bytes,bucketStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem bucketNext_effect (s : State) :
    let t := runDecoded bucketNext s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x24 + 1#64 < s.readReg64 .x21 then (-60#64) else 12#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 + 1#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [bucketNext_bytes,bucketNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem runningStart_effect (s : State) :
    let t := runDecoded runningStart s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 4#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = 255#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [runningStart_bytes,runningStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem runningNext_effect (s : State) :
    let t := runDecoded runningNext s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x24 + (-1#64) ≠ 0#64 then (-92#64) else 8#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 + (-1#64) ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  have pred (v : BitVec 64) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v + (-1#64) := by
    rw [← show ~~~(1#64) = 18446744073709551614#64 by decide,addWithCarry64_sub,BitVec.sub_eq_add_neg]
  simp (config := {decide := true}) [runningNext_bytes,runningNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,pred,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem totalGuard_effect (s : State) :
    let t := runDecoded totalGuard s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x25 = 0#64 then 68#64 else 4#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [totalGuard_bytes,totalGuardOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem twiceStart_effect (s : State) :
    let t := runDecoded twiceStart s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + 8#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = 8#64 ∧
    t.readReg64 .x25 = s.readReg64 .x25 + (-1#64) ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  have pred (v : BitVec 64) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v + (-1#64) := by
    rw [← show ~~~(1#64) = 18446744073709551614#64 by decide,addWithCarry64_sub,BitVec.sub_eq_add_neg]
  simp (config := {decide := true}) [twiceStart_bytes,twiceStartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,pred,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem twiceNext_effect (s : State) :
    let t := runDecoded twiceNext s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.readReg64 .x24 + (-1#64) ≠ 0#64 then (-44#64) else 8#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 + (-1#64) ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  have pred (v : BitVec 64) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v + (-1#64) := by
    rw [← show ~~~(1#64) = 18446744073709551614#64 by decide,addWithCarry64_sub,BitVec.sub_eq_add_neg]
  simp (config := {decide := true}) [twiceNext_bytes,twiceNextOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,pred,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem restart_effect (s : State) :
    let t := runDecoded restart s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (-340#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [restart_bytes,restartOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem success_effect (s : State) :
    let t := runDecoded success s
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
    t.readReg64 .x0 = 0#64 := by
  simp (config := {decide := true}) [success_bytes,successOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

#print axioms twiceNext_effect
end Crypto.Kzg.G1Lincomb.ARM64
