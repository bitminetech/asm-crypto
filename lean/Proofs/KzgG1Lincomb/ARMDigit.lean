import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.ARMOperations

namespace Crypto.Kzg.G1Lincomb.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 4400000

set_option linter.unusedSimpArgs false


private theorem extend_zero (x : BitVec 8) : x.setWidth 64 = 0#64 ↔ x = 0#8 := by
  revert x; decide +kernel

theorem scanDigit_effect (s : State)
    (read : s.mem.canRead (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) 1 = true) :
    let t := runDecoded scanDigit s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.mem.read8 (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) ≠ 0#8 then 32#64 else 12#64) ∧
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
    t.readReg64 .x10 = (s.mem.read8 (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25))).zeroExtend 64 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x24,Reg.x25] at read
  simp (config := {decide := true}) [scanDigit_bytes,scanDigitOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,Memory.readSized,Reg.x22,Reg.x24,Reg.x25,read,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,extend_zero,BitVec.add_assoc,BitVec.lt_def]
  all_goals try split <;> simp_all [extend_zero,BitVec.add_assoc]

theorem bucketDigit_effect (s : State)
    (read : s.mem.canRead (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) 1 = true) :
    let t := runDecoded bucketDigit s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.mem.read8 (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25)) = 0#8 then 60#64 else 12#64) ∧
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
    t.readReg64 .x10 = (s.mem.read8 (s.readReg64 .x22 + ((s.readReg64 .x24 <<< 5) + s.readReg64 .x25))).zeroExtend 64 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x24,Reg.x25] at read
  simp (config := {decide := true}) [bucketDigit_bytes,bucketDigitOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,Memory.readSized,Reg.x22,Reg.x24,Reg.x25,read,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,extend_zero,BitVec.add_assoc,BitVec.lt_def]
  all_goals try split <;> simp_all [extend_zero,BitVec.add_assoc]

#print axioms bucketDigit_effect
end Crypto.Kzg.G1Lincomb.ARM64
