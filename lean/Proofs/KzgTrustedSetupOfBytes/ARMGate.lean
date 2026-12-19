import Proofs.KzgTrustedSetupOfBytes.ARMCode
import Proofs.BlsExpandMessageXmd.ARMEvents

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64

open Crypto.KzgTrustedSetupOfBytes.Image

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

theorem cmp_zero (a b : BitVec 64) :
    (Arm64.AddWithCarry64 a (~~~b) true).2.z = decide (a = b) := by
  have zero : (Arm64.AddWithCarry64 a (~~~b) true).2.z = (a-b == 0#64) :=
    congrArg (fun w => w == 0#64) (addWithCarry64_sub a b)
  rw [zero]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]

def firstOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 16),
   .moveWide .W64 .MOVZ .x10 3 16, .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0, .bCond .NE 224]

theorem first_shape : checkStraightLine (routineImage arm64Instructions) 44 firstOps = true := by
  decide +kernel

def firstCount (s : State) := s.mem.read64 (s.readReg64 .x19+16#64)

def firstTest (s : State) :=
  let t := (s.writeReg64 .x9 (firstCount s)).writeReg64 .x10 196608#64
  (t.setPState (Arm64.AddWithCarry64 (firstCount s) (~~~(196608#64)) true).2).setPC
    (s.pc + if firstCount s = 196608#64 then 16#64 else 236#64)

theorem first_effect (s : State) (d : s.mem.canRead (s.readReg64 .x19+16#64) 8 = true) :
    runDecoded firstOps s = firstTest s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d
  simp (config := {decide := true}) [firstOps,firstTest,firstCount,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,Arm64.execMoveWide,
    Arm64.ConditionHolds,BitVec.add_assoc]
  have z := cmp_zero (firstCount s) (196608#64)
  simp (config := {decide := true}) [firstCount,State.readReg64,Arm64.RegFile.read] at z
  rw [z]
  simp only [decide_eq_false_iff_not,ite_not]
  split <;> rfl

def firstLog (s : State) :=
  observations s.pc s.sp (firstTest s).pc [load (s.readReg64 .x19+16#64),[],[]]

theorem first_events (s : State) (d : s.mem.canRead (s.readReg64 .x19+16#64) 8 = true) :
    decodedEvents firstOps s = firstLog s := by
  rw [firstLog,← first_effect s d]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d
  simp (config := {decide := true}) [firstOps,observations,load,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.MemWidth.bytes,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,Arm64.execMoveWide]
  split <;> rfl

def middleOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x20 16),
   .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0, .bCond .NE 212]

theorem middle_shape : checkStraightLine (routineImage arm64Instructions) 60 middleOps = true := by
  decide +kernel

def middleCount (s : State) := s.mem.read64 (s.readReg64 .x20+16#64)

def middleTest (s : State) :=
  let t := (s.writeReg64 .x9 (middleCount s))
  (t.setPState (Arm64.AddWithCarry64 (middleCount s) (~~~(s.readReg64 .x10)) true).2).setPC
    (s.pc + if middleCount s = s.readReg64 .x10 then 12#64 else 220#64)

theorem middle_effect (s : State) (d : s.mem.canRead (s.readReg64 .x20+16#64) 8 = true) :
    runDecoded middleOps s = middleTest s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d
  simp (config := {decide := true}) [middleOps,middleTest,middleCount,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,
    Arm64.ConditionHolds,BitVec.add_assoc]
  have z := cmp_zero (middleCount s) (s.readReg64 .x10)
  simp (config := {decide := true}) [middleCount,State.readReg64,Arm64.RegFile.read] at z
  rw [z]
  simp only [decide_eq_false_iff_not,ite_not]
  split <;> rfl

def middleLog (s : State) :=
  observations s.pc s.sp (middleTest s).pc [load (s.readReg64 .x20+16#64),[]]

theorem middle_events (s : State) (d : s.mem.canRead (s.readReg64 .x20+16#64) 8 = true) :
    decodedEvents middleOps s = middleLog s := by
  rw [middleLog,← middle_effect s d]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d
  simp (config := {decide := true}) [middleOps,observations,load,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.MemWidth.bytes,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC]
  split <;> rfl

def lastOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x21 16),
   .moveWide .W64 .MOVZ .x10 6240 0, .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0, .bCond .NE 196]

theorem last_shape : checkStraightLine (routineImage arm64Instructions) 72 lastOps = true := by
  decide +kernel

def lastCount (s : State) := s.mem.read64 (s.readReg64 .x21+16#64)

def lastTest (s : State) :=
  let t := (s.writeReg64 .x9 (lastCount s)).writeReg64 .x10 6240#64
  (t.setPState (Arm64.AddWithCarry64 (lastCount s) (~~~(6240#64)) true).2).setPC
    (s.pc + if lastCount s = 6240#64 then 16#64 else 208#64)

theorem last_effect (s : State) (d : s.mem.canRead (s.readReg64 .x21+16#64) 8 = true) :
    runDecoded lastOps s = lastTest s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d
  simp (config := {decide := true}) [lastOps,lastTest,lastCount,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,Arm64.execMoveWide,
    Arm64.ConditionHolds,BitVec.add_assoc]
  have z := cmp_zero (lastCount s) (6240#64)
  simp (config := {decide := true}) [lastCount,State.readReg64,Arm64.RegFile.read] at z
  rw [z]
  simp only [decide_eq_false_iff_not,ite_not]
  split <;> rfl

def lastLog (s : State) :=
  observations s.pc s.sp (lastTest s).pc [load (s.readReg64 .x21+16#64),[],[]]

theorem last_events (s : State) (d : s.mem.canRead (s.readReg64 .x21+16#64) 8 = true) :
    decodedEvents lastOps s = lastLog s := by
  rw [lastLog,← last_effect s d]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d
  simp (config := {decide := true}) [lastOps,observations,load,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.MemWidth.bytes,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,Arm64.execMoveWide]
  split <;> rfl

#print axioms cmp_zero
#print axioms first_shape
#print axioms first_effect
#print axioms first_events
#print axioms middle_shape
#print axioms middle_effect
#print axioms middle_events
#print axioms last_shape
#print axioms last_effect
#print axioms last_events

end Crypto.Kzg.TrustedSetupOfBytes.ARM64
