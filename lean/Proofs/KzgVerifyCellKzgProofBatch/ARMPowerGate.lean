import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerOps

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def checkedStatus (s : State) := runDecoded (code .status) s
def checkedCount (s : State) := runDecoded (code .empty) s

theorem status_effect (s : State) (ok : s.readReg64 .x0 = 0) :
    Arrays.Keep s (checkedStatus s) ∧ (checkedStatus s).mem = s.mem ∧
    (checkedStatus s).pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [checkedStatus,code,runDecoded,execInstWithSvc,
    State.readReg,State.advancePC,ok,Arrays.Keep]
  simp only [State.readReg64,and_self]

theorem count_effect (s : State) :
    Arrays.Keep s (checkedCount s) ∧ (checkedCount s).mem = s.mem ∧
    (checkedCount s).pc = s.pc + if s.readReg64 .x26 = 0 then 76#64 else 4#64 := by
  simp (config := {decide := true}) [checkedCount,code,runDecoded,execInstWithSvc,
    State.readReg,State.advancePC,State.setPC,Arrays.Keep]
  split <;> simp only [State.readReg64,and_self]

#print axioms status_effect
#print axioms count_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
