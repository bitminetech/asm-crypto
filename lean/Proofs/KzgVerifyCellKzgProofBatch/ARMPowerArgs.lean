import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerBegin
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def args (s : State) := runDecoded (code .args) s
def output (s : State) := s.readReg64 .x27 + (s.readReg64 .x28 <<< 5)

theorem args_effect (s : State) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x0 = output s - 32#64 ∧ t.readReg64 .x1 = s.readReg64 .x24 + 262144#64 ∧
    t.readReg64 .x2 = output s ∧ t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  have sub (x : BitVec 64) : (AddWithCarry64 x 18446744073709551583#64 true).1 = x - 32#64 :=
    addWithCarry64_sub x 32#64
  simp (config := {decide := true}) [args,output,Arrays.Keep,runDecoded,code,sub,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc]

theorem args_trace (s t : State) (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) :
    decodedEvents (code .args) s = decodedEvents (code .args) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,State.writeReg,State.writeReg64,
    State.advancePC,pc,sp]

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
