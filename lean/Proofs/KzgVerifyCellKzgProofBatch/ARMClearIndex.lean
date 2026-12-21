import Proofs.KzgVerifyCellKzgProofBatch.ARMClearLoop

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}

def index (s : State) := runDecoded (code .index) s

theorem index_effect (s : State) :
    Arrays.Keep s (index s) ∧ (index s).pc = s.pc + 4#64 ∧
    (index s).readReg64 .x27 = 0 ∧
    (index s).mem = s.mem := by
  simp (config := {decide := true}) [index,code,runDecoded,Arrays.Keep,execInstWithSvc,
    execMoveWide,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,
    RegFile.read,RegFile.write]

theorem index_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .index) s = decodedEvents (code .index) t := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,pc,sp]

#print axioms index_effect
#print axioms index_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
