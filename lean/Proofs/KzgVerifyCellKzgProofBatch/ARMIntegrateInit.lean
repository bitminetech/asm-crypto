import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateTotal
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def init (s : State) := runDecoded (code .init) s

theorem init_effect (s : State) :
    Arrays.Keep s (init s) ∧ (init s).mem = s.mem ∧ (init s).pc = s.pc + 4#64 ∧
    (init s).readReg64 .x13 = 0 ∧ (init s).readReg64 .x27 = s.readReg64 .x27 ∧
    (init s).readReg64 .x28 = s.readReg64 .x28 := by
  simp (config := {decide := true}) [init,code,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.write,RegFile.read,Arrays.Keep]

theorem init_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .init) s = decodedEvents (code .init) t := by
  simp [decodedEvents,instructionObservation,dataAccesses,code,pc,sp,execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC]

#print axioms init_effect
#print axioms init_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
