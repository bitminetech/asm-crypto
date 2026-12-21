import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketCount

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)



def firstArgs (s : State) := runDecoded (code .first) s

theorem firstArgs_effect (s : State) :
    let t := firstArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x11 = s.readReg64 .x24 + 268416#64 ∧
    t.readReg64 .x12 = s.readReg64 .x28 + 8#64 := by
  simp (config := {decide := true}) [firstArgs,Arrays.Keep,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,BitVec.add_assoc]

theorem firstArgs_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .first) s = decodedEvents (code .first) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,execAddSubImm,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC]

#print axioms firstArgs_effect
#print axioms firstArgs_trace

def powerArgs (s : State) := runDecoded (code .power) s

theorem powerArgs_effect (s : State) :
    let t := powerArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 20#64 ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x11 = s.readReg64 .x19 + 1198080#64 ∧
    t.readReg64 .x12 = s.readReg64 .x28 + 152#64 := by
  simp (config := {decide := true}) [powerArgs,Arrays.Keep,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,BitVec.add_assoc]

theorem powerArgs_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .power) s = decodedEvents (code .power) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,execAddSubImm,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC]

#print axioms powerArgs_effect
#print axioms powerArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
