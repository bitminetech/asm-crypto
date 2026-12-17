import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCapacity

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

def boundState (s : State) (a b : BitVec 64) (stop : BitVec 64) :=
  (s.setPState (AddWithCarry64 a (~~~b) true).2).setPC
    (s.pc + if a.toNat < b.toNat then 8#64 else stop)

theorem commitExit_effect (s : State) :
    runDecoded (commitTest ++ commitExit) s =
      boundState s (s.readReg64 .x28) (s.readReg64 .x26) 44#64 := by
  rw [commitTest_bytes,commitExit_bytes]
  simp (config := {decide := true}) [commitTestOps,commitExitOps,boundState,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,State.setPState,ConditionHolds,BitVec.add_assoc,Reg.x28,Reg.x26]
  split <;> simp_all

theorem indexExit_effect (s : State) :
    runDecoded (indexTest ++ indexExit) s =
      boundState s (s.readReg64 .x28) (s.readReg64 .x27) 28#64 := by
  rw [indexTest_bytes,indexExit_bytes]
  simp (config := {decide := true}) [indexTestOps,indexExitOps,boundState,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,State.setPState,ConditionHolds,BitVec.add_assoc,Reg.x28,Reg.x27]
  split <;> simp_all

theorem proofExit_effect (s : State) :
    runDecoded (proofTest ++ proofExit) s =
      boundState s (s.readReg64 .x28) (s.readReg64 .x27) 36#64 := by
  rw [proofTest_bytes,proofExit_bytes]
  simp (config := {decide := true}) [proofTestOps,proofExitOps,boundState,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,State.setPState,ConditionHolds,BitVec.add_assoc,Reg.x28,Reg.x27]
  split <;> simp_all

theorem cellExit_effect (s : State) :
    runDecoded (cellTest ++ cellExit) s =
      boundState s (s.readReg64 .x28) (s.readReg64 .x27) 36#64 := by
  rw [cellTest_bytes,cellExit_bytes]
  simp (config := {decide := true}) [cellTestOps,cellExitOps,boundState,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,State.setPState,ConditionHolds,BitVec.add_assoc,Reg.x28,Reg.x27]
  split <;> simp_all

theorem indexBad_effect (s : State) :
    runDecoded ((readIndex.drop 1) ++ indexBad) s =
      boundState s (s.readReg64 .x9) (s.readReg64 .x26) 308#64 := by
  rw [readIndex_bytes,indexBad_bytes]
  simp (config := {decide := true}) [readIndexOps,indexBadOps,boundState,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,State.setPState,ConditionHolds,BitVec.add_assoc,Reg.x9,Reg.x26]
  split <;> simp_all

#print axioms commitExit_effect
#print axioms indexExit_effect
#print axioms proofExit_effect
#print axioms cellExit_effect
#print axioms indexBad_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
