import Proofs.KzgVerifyCellKzgProofBatch.ScaleExponent
import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleCursor
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.P256.ModAdd.ARM64 (WriteBlock)
def init (s : State) := runDecoded (code .init) s
def Allowed (s : State) := WriteBlock s.mem (s.readReg64 .x24 + 262208#64)

theorem init_effect (s : State) (ok : Allowed s) :
    Arrays.Keep s (init s) ∧ (init s).pc = s.pc + 24#64 ∧
    (init s).readReg64 .x27 = 0 ∧ (init s).readReg64 .x28 = s.readReg64 .x24 + 262176#64 ∧
    (init s).mem = Scaling.init s.mem (s.readReg64 .x24 + 262208#64) := by
  obtain ⟨a,b,d,e⟩ := ok
  simp [State.readReg64,RegFile.read,BitVec.add_assoc] at a b d e
  simp (config := {decide := true}) [init,Arrays.Keep,code,Scaling.init,Crypto.HMACSHA256.ARM64.writeWords,
    execAddSubImm,evalAddSub,addWithCarry64_add,execMoveWide,execStp,State.setMem,Memory.writeSized,
    a,b,d,e,canWrite_write64,runDecoded,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem init_trace (s t : State) (ls : Allowed s) (lt : Allowed t) (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) (work : s.readReg64 .x24 = t.readReg64 .x24) :
    decodedEvents (code .init) s = decodedEvents (code .init) t := by
  obtain ⟨a,b,d,e⟩ := ls
  obtain ⟨f,g,h,j⟩ := lt
  rw [work] at a b d e
  simp [State.readReg64,RegFile.read,BitVec.add_assoc] at work a b d e f g h j
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,
    execAddSubImm,evalAddSub,addWithCarry64_add,execMoveWide,execStp,State.setMem,Memory.writeSized,
    a,b,d,e,f,g,h,j,canWrite_write64,execInstWithSvc,pc,sp,work,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms init_effect
#print axioms init_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
