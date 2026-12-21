import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketSource

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)



def flipArgs (s : State) := runDecoded (code .flip) s

theorem flipArgs_effect (s : State) :
    let t := flipArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 12#64 ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x0 = s.readReg64 .x24 + 268704#64 ∧
    t.readReg64 .x1 = s.readReg64 .x28 + 584#64 := by
  simp (config := {decide := true}) [flipArgs,Arrays.Keep,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,BitVec.add_assoc]

theorem flipArgs_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .flip) s = decodedEvents (code .flip) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,execAddSubImm,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC]

#print axioms flipArgs_effect
#print axioms flipArgs_trace

def subtractArgs (s : State) := runDecoded (code .subtract) s

theorem subtractArgs_effect (s : State) :
    let t := subtractArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x0 = s.readReg64 .x24 + 268560#64 ∧
    t.readReg64 .x1 = s.readReg64 .x28 + 584#64 ∧
    t.readReg64 .x2 = s.readReg64 .x28 + 728#64 := by
  simp (config := {decide := true}) [subtractArgs,Arrays.Keep,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,BitVec.add_assoc]

theorem subtractArgs_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .subtract) s = decodedEvents (code .subtract) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,execAddSubImm,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC]

#print axioms subtractArgs_effect
#print axioms subtractArgs_trace

def sumArgs (s : State) := runDecoded (code .sum) s

theorem sumArgs_effect (s : State) :
    let t := sumArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x0 = s.readReg64 .x28 + 728#64 ∧
    t.readReg64 .x1 = s.readReg64 .x24 + 268848#64 ∧
    t.readReg64 .x2 = s.readReg64 .x28 + 440#64 := by
  simp (config := {decide := true}) [sumArgs,Arrays.Keep,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,BitVec.add_assoc]

theorem sumArgs_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .sum) s = decodedEvents (code .sum) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,execAddSubImm,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC]

#print axioms sumArgs_effect
#print axioms sumArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
