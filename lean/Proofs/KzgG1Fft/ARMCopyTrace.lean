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

theorem copy_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (a : s.readReg64 .x9 = t.readReg64 .x9) (b : s.readReg64 .x10 = t.readReg64 .x10)
    (c : s.readReg64 .x26 = t.readReg64 .x26)
    (rs : s.mem.canRead (s.readReg64 .x9 + s.readReg64 .x10) 8 = true)
    (ws : s.mem.canWrite (s.readReg64 .x26 + s.readReg64 .x10) 8 = true)
    (rt : t.mem.canRead (t.readReg64 .x9 + t.readReg64 .x10) 8 = true)
    (wt : t.mem.canWrite (t.readReg64 .x26 + t.readReg64 .x10) 8 = true) :
    decodedEvents copy s = decodedEvents copy t ∧ (decodedEvents copy s).length = 5 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x9,Reg.x10,Reg.x26] at a b c rs ws rt wt
  rw [a,b] at rs
  rw [c,b] at ws
  simp (config := {decide := true}) [copy_bytes,copyOps,pc,a,b,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,execBitfield,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,c,rs,ws,rt,wt,Reg.x9,Reg.x10,Reg.x26,execLdr,execStr,checkAddrSPAligned,checkRegSPAligned,
     AddrMode.baseReg,evalAddrMode,extendVal,Memory.readSized,Memory.writeSized,State.setPState,
     ConditionHolds,State.setMem] <;> split <;> simp


#print axioms copy_public
end Crypto.Kzg.G1Fft.ARM64
