import Proofs.KzgVerifyCellKzgProofBatch.ARMResetLoop

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}

def setup (s : State) := runDecoded (code .setup) s

theorem setup_effect (s : State) :
    Arrays.Keep s (setup s) ∧ (setup s).mem = s.mem ∧
    ptr (setup s) = s.readReg64 .x24 + 262240#64 ∧ left (setup s) = 128#64 ∧
    (setup s).readReg64 .x28 = s.readReg64 .x24 + 262240#64 ∧ (setup s).pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [setup,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,execMoveWide,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.write,RegFile.read,Arrays.Keep,ptr,left,BitVec.add_assoc]

theorem setup_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .setup) s = decodedEvents (code .setup) t := by
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,code,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,
    shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.write,RegFile.read,BitVec.add_assoc,pc,sp]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
