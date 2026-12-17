import Proofs.KzgG1Lincomb.ARMCopyWord

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
variable {s t : Arm64.State}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem initWord_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (a : s.readReg64 .x11 = t.readReg64 .x11) (b : s.readReg64 .x9 = t.readReg64 .x9)
    (c : s.readReg64 .x19 = t.readReg64 .x19)
    (rs : s.mem.canRead (s.readReg64 .x11 + s.readReg64 .x9) 8 = true)
    (ws : s.mem.canWrite (s.readReg64 .x19 + s.readReg64 .x9) 8 = true)
    (rt : t.mem.canRead (t.readReg64 .x11 + t.readReg64 .x9) 8 = true)
    (wt : t.mem.canWrite (t.readReg64 .x19 + t.readReg64 .x9) 8 = true) :
    decodedEvents initWord s = decodedEvents initWord t ∧ (decodedEvents initWord s).length = 5 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x9,Reg.x19] at a b c rs ws rt wt
  rw [a,b] at rs
  rw [c,b] at ws
  simp (config := {decide := true}) [initWord_bytes,initWordOps,pc,a,b,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,c,rs,ws,rt,wt,Reg.x11,Reg.x9,Reg.x19,execLdr,execStr,checkAddrSPAligned,checkRegSPAligned,
     AddrMode.baseReg,evalAddrMode,extendVal,Memory.readSized,Memory.writeSized,State.setPState,
     ConditionHolds,State.setMem] <;> split <;> simp


theorem clearWord_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (a : s.readReg64 .x11 = t.readReg64 .x11) (b : s.readReg64 .x9 = t.readReg64 .x9)
    (c : s.readReg64 .x13 = t.readReg64 .x13)
    (rs : s.mem.canRead (s.readReg64 .x11 + s.readReg64 .x9) 8 = true)
    (ws : s.mem.canWrite (s.readReg64 .x13 + s.readReg64 .x9) 8 = true)
    (rt : t.mem.canRead (t.readReg64 .x11 + t.readReg64 .x9) 8 = true)
    (wt : t.mem.canWrite (t.readReg64 .x13 + t.readReg64 .x9) 8 = true) :
    decodedEvents clearWord s = decodedEvents clearWord t ∧ (decodedEvents clearWord s).length = 5 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x9,Reg.x13] at a b c rs ws rt wt
  rw [a,b] at rs
  rw [c,b] at ws
  simp (config := {decide := true}) [clearWord_bytes,clearWordOps,pc,a,b,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,c,rs,ws,rt,wt,Reg.x11,Reg.x9,Reg.x13,execLdr,execStr,checkAddrSPAligned,checkRegSPAligned,
     AddrMode.baseReg,evalAddrMode,extendVal,Memory.readSized,Memory.writeSized,State.setPState,
     ConditionHolds,State.setMem] <;> split <;> simp


theorem bucketWord_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (a : s.readReg64 .x23 = t.readReg64 .x23) (b : s.readReg64 .x9 = t.readReg64 .x9)
    (c : s.readReg64 .x26 = t.readReg64 .x26)
    (rs : s.mem.canRead (s.readReg64 .x23 + s.readReg64 .x9) 8 = true)
    (ws : s.mem.canWrite (s.readReg64 .x26 + s.readReg64 .x9) 8 = true)
    (rt : t.mem.canRead (t.readReg64 .x23 + t.readReg64 .x9) 8 = true)
    (wt : t.mem.canWrite (t.readReg64 .x26 + t.readReg64 .x9) 8 = true) :
    decodedEvents bucketWord s = decodedEvents bucketWord t ∧ (decodedEvents bucketWord s).length = 5 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x23,Reg.x9,Reg.x26] at a b c rs ws rt wt
  rw [a,b] at rs
  rw [c,b] at ws
  simp (config := {decide := true}) [bucketWord_bytes,bucketWordOps,pc,a,b,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,c,rs,ws,rt,wt,Reg.x23,Reg.x9,Reg.x26,execLdr,execStr,checkAddrSPAligned,checkRegSPAligned,
     AddrMode.baseReg,evalAddrMode,extendVal,Memory.readSized,Memory.writeSized,State.setPState,
     ConditionHolds,State.setMem] <;> split <;> simp


#print axioms bucketWord_public
end Crypto.Kzg.G1Lincomb.ARM64
