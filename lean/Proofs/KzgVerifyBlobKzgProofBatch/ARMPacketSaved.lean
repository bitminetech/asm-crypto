import Proofs.KzgVerifyBlobKzgProofBatch.ARMCountPlan

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


theorem held (kind : Kind) (p : Placement) (base : BitVec 64) (s : State) :
    Tail.Held s (launch kind p base s) := by
  apply PointFront.savedHeld
  cases kind <;> simp (config := {decide := true}) [launch,Calls.entered,State.setPC,runDecoded,ops,move,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,
    evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC]

#print axioms held
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup
