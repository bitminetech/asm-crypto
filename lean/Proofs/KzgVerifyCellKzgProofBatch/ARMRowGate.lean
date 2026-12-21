import Proofs.KzgVerifyCellKzgProofBatch.ARMPointWrites

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def raw (k : Rows) : BitVec 64 := if k = .cells then 10 else 5

def delta : Rows → BitVec 64
  | .commitments => 1556
  | .cells => 1300
  | .proofs => 1308

def gated (k : Rows) (s : State) := s.setPC (s.pc +
    if s.readReg64 .x0 = 0 then 4#64 else delta k)

theorem gate (k : Rows) (s : State) : runDecoded (resultTest k) s = gated k s := by
  cases k <;> simp (config := {decide := true}) [resultTest,runDecoded,execInstWithSvc,
    State.readReg,State.advancePC,State.setPC,gated,delta]
  all_goals split <;> rfl

theorem gate_log (k : Rows) (s : State) :
    decodedEvents (resultTest k) s = [⟨s.pc,(gated k s).pc,s.sp,s.sp,[]⟩] := by
  rw [← gate]
  simp [resultTest,runDecoded,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,State.setPC]
  split <;> rfl

#print axioms gate
#print axioms gate_log
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
