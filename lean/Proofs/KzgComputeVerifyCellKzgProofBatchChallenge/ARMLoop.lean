import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMBounds

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

def increment (s : State) (back : BitVec 64) :=
  (s.writeReg64 .x28 (s.readReg64 .x28 + 1#64)).setPC (s.pc + back)

theorem startIndex_effect (s : State) :
    runDecoded startIndex s = (s.writeReg64 .x28 0).advancePC := by
  rw [startIndex_bytes]
  rfl

theorem startProof_effect (s : State) :
    runDecoded startProof s = (s.writeReg64 .x28 0).advancePC := by
  rw [startProof_bytes]
  rfl

theorem startCell_effect (s : State) :
    runDecoded startCell s = (s.writeReg64 .x28 0).advancePC := by
  rw [startCell_bytes]
  rfl

theorem commit_advance (s : State) :
    runDecoded (commitNext ++ commitBack) s = increment s (-36#64) := by
  rw [commitNext_bytes,commitBack_bytes]
  simp (config := {decide := true}) [commitNextOps,commitBackOps,increment,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,State.writeReg,State.readReg,
    State.setPC,State.advancePC,BitVec.add_assoc]

theorem index_advance (s : State) :
    runDecoded (indexNext ++ indexBack) s = increment s (-20#64) := by
  rw [indexNext_bytes,indexBack_bytes]
  simp (config := {decide := true}) [indexNextOps,indexBackOps,increment,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,State.writeReg,State.readReg,
    State.setPC,State.advancePC,BitVec.add_assoc]

theorem proof_advance (s : State) :
    runDecoded (proofNext ++ proofBack) s = increment s (-28#64) := by
  rw [proofNext_bytes,proofBack_bytes]
  simp (config := {decide := true}) [proofNextOps,proofBackOps,increment,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,State.writeReg,State.readReg,
    State.setPC,State.advancePC,BitVec.add_assoc]

theorem cell_advance (s : State) :
    runDecoded (cellNext ++ cellBack) s = increment s (-28#64) := by
  rw [cellNext_bytes,cellBack_bytes]
  simp (config := {decide := true}) [cellNextOps,cellBackOps,increment,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,State.writeReg,State.readReg,
    State.setPC,State.advancePC,BitVec.add_assoc]

#print axioms commit_advance
#print axioms index_advance
#print axioms proof_advance
#print axioms cell_advance
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
