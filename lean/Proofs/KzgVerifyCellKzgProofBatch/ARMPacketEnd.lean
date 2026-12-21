import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketPoints

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)



def twistArgs (s : State) := runDecoded (code .twist) s

theorem twistArgs_effect (s : State) :
    let t := twistArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 8#64 ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x0 = s.readReg64 .x19 + 1179648#64 ∧
    t.readReg64 .x1 = s.readReg64 .x28 + 584#64 := by
  simp (config := {decide := true}) [twistArgs,Arrays.Keep,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,BitVec.add_assoc]

theorem twistArgs_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .twist) s = decodedEvents (code .twist) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,execAddSubImm,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC]

#print axioms twistArgs_effect
#print axioms twistArgs_trace

def checkArgs (s : State) := runDecoded (code .check) s

theorem checkArgs_effect (s : State) :
    let t := checkArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x0 = s.readReg64 .x28 ∧
    t.readReg64 .x1 = s.readReg64 .x24 + 269864#64 ∧
    t.readReg64 .x2 = s.readReg64 .x25 := by
  simp (config := {decide := true}) [checkArgs,Arrays.Keep,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,Crypto.BlsFp12Conjugate.ARM64.move,execLogicalShift,evalLogical,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,BitVec.add_assoc]

theorem checkArgs_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .check) s = decodedEvents (code .check) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,execAddSubImm,evalAddSub,Crypto.BlsFp12Conjugate.ARM64.move,execLogicalShift,evalLogical,
    State.writeReg,State.writeReg64,State.advancePC]

#print axioms checkArgs_effect
#print axioms checkArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
