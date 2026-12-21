import Proofs.KzgRecoverCellsAndKzgProofs.ARMDescendOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Descending.Control

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)

theorem branch (s : State) :
    runDecoded (code .test) s =
      s.setPC (s.pc + if s.readReg64 .x27 = 0 then 52#64 else 4#64) := by
  simp (config := {decide := true}) [code,runDecoded,execInstWithSvc,
    State.readReg,State.readReg64,State.advancePC,State.setPC,RegFile.read]
  split <;> simp_all

theorem advance (s : State) :
    runDecoded (code .back) s =
      (s.writeReg64 .x27 (s.readReg64 .x27 - 1)).setPC (s.pc + (-44#64)) := by
  change (s.writeReg64 .x27 (AddWithCarry64 (s.readReg64 .x27) (~~~1#64) true).1).setPC
    (s.pc + 4#64 + (-48#64)) = _
  rw [addWithCarry64_sub,BitVec.add_assoc]
  rfl

theorem events (s : State) :
    decodedEvents (code .test) s = observations s.pc s.sp (runDecoded (code .test) s).pc [] ∧
    decodedEvents (code .back) s = observations s.pc s.sp (runDecoded (code .back) s).pc [[]] := by
  simp (config := {decide := true}) [code,observations,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,
    evalAddSub,State.writeReg,State.writeReg64,State.advancePC,State.setPC]
  all_goals try split <;> rfl

theorem same_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (i : s.readReg64 .x27 = t.readReg64 .x27) :
    decodedEvents (code .test) s = decodedEvents (code .test) t ∧
    decodedEvents (code .back) s = decodedEvents (code .back) t := by
  rw [(events s).1,(events t).1,(events s).2,(events t).2,branch,branch,advance,advance]
  simp only [State.setPC,pc,sp,i,and_self]

#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Descending.Control
