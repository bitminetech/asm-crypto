import Proofs.KzgRecoverCellsAndKzgProofs.ARMParseSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows

open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def gated (s : State) := s.setPC (s.pc +
    if s.readReg64 .x0 = 0 then 4#64 else 868#64)

theorem gate (s : State) : runDecoded (code .result) s = gated s := by
  simp (config := {decide := true}) [code,runDecoded,execInstWithSvc,
    State.readReg,State.advancePC,State.setPC,gated]
  all_goals split <;> rfl

theorem gate_log (s : State) :
    decodedEvents (code .result) s = [⟨s.pc,(gated s).pc,s.sp,s.sp,[]⟩] := by
  rw [← gate]
  simp [code,runDecoded,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,State.setPC]
  split <;> rfl

#print axioms gate
#print axioms gate_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
