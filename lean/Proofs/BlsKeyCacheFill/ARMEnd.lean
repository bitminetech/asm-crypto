import Proofs.BlsKeyCacheFill.ARMLocate

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.ARM64.Imported
open Arm64 (State Instr)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem end_effect (s : State) :
    runDecoded checkEnd s =
      (s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~s.readReg64 .x21) true).2).setPC
        (s.pc + if s.readReg64 .x20 < s.readReg64 .x21 then 8#64 else 256#64) := by
  rw [bounds_bytes.2.2.2.2]
  simp (config := {decide := true}) [runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubShift,
    Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,
    State.setPC,State.advancePC,Arm64.ConditionHolds,carry64_sub_ge,BitVec.add_assoc,BitVec.lt_def]
  split <;> split <;> first | rfl | omega

end Crypto.BlsKeyCacheFill.ARM64
