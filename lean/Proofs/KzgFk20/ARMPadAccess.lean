import Proofs.KzgFk20.ARMPadFinish
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

theorem firstAxis_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents firstAxis s = decodedEvents firstAxis t ∧ (decodedEvents firstAxis s).length = 5 := by
  simp (config := {decide := true}) [firstAxis,padOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem secondAxis_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents secondAxis s = decodedEvents secondAxis t ∧ (decodedEvents secondAxis s).length = 3 := by
  simp (config := {decide := true}) [secondAxis,padOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem lastAxis_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents lastAxis s = decodedEvents lastAxis t ∧ (decodedEvents lastAxis s).length = 1 := by
  simp (config := {decide := true}) [lastAxis,padOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem copyPair_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (src : s.readReg64 .x11 = t.readReg64 .x11)
    (dst : s.readReg64 .x12 = t.readReg64 .x12)
    (r : s.mem.canRead (s.readReg64 .x11) 8 = true)
    (r' : s.mem.canRead (s.readReg64 .x11 + 8#64) 8 = true)
    (v : t.mem.canRead (t.readReg64 .x11) 8 = true)
    (v' : t.mem.canRead (t.readReg64 .x11 + 8#64) 8 = true)
    (w : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (w' : s.mem.canWrite (s.readReg64 .x12 + 8#64) 8 = true)
    (z : t.mem.canWrite (t.readReg64 .x12) 8 = true)
    (z' : t.mem.canWrite (t.readReg64 .x12 + 8#64) 8 = true) :
    decodedEvents copyPair s = decodedEvents copyPair t ∧ (decodedEvents copyPair s).length = 2 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x12] at src r r' v v' dst w w' z z'
  simp (config := {decide := true}) [copyPair,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execLdp,execStp,
    checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    State.setMem,RegFile.read,RegFile.write,Reg.x11,Reg.x12,BitVec.add_assoc,pc,sp,src,v,v',dst,z,z',w,w']
  all_goals simp_all [BitVec.add_assoc]


theorem zeroPair_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)

    (dst : s.readReg64 .x12 = t.readReg64 .x12)
    (w : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (w' : s.mem.canWrite (s.readReg64 .x12 + 8#64) 8 = true)
    (z : t.mem.canWrite (t.readReg64 .x12) 8 = true)
    (z' : t.mem.canWrite (t.readReg64 .x12 + 8#64) 8 = true) :
    decodedEvents zeroPair s = decodedEvents zeroPair t ∧ (decodedEvents zeroPair s).length = 1 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x12] at dst w w' z z'
  simp (config := {decide := true}) [zeroPair,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execLdp,execStp,
    checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    State.setMem,RegFile.read,RegFile.write,Reg.x11,Reg.x12,BitVec.add_assoc,pc,sp,dst,z,z',w,w']
  all_goals simp_all [BitVec.add_assoc]

end Crypto.Kzg.Fk20.ARM64
