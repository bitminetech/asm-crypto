import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSetupOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


def arg0 (kind : Kind) (s : State) := match kind with
  | .flip => s.readReg64 .x19 + 1179936#64
  | .check => s.readReg64 .x28
def arg1 (kind : Kind) (s : State) := match kind with
  | .flip => s.readReg64 .x28 + 152#64
  | .check => s.readReg64 .x23 + 525800#64
def arg2 (kind : Kind) (s : State) := match kind with
  | .flip => s.readReg64 .x2
  | .check => s.readReg64 .x24

theorem effect (kind : Kind) (s : State) :
    let t := runDecoded (ops kind) s
    t.readReg64 .x0 = arg0 kind s ∧ t.readReg64 .x1 = arg1 kind s ∧
    t.readReg64 .x2 = arg2 kind s ∧ t.pc = s.pc + BitVec.ofNat 64 (size kind) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  cases kind <;> simp (config := {decide := true}) [runDecoded,ops,move,arg0,arg1,arg2,size,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,
    evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc]

open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem same_trace (kind : Kind) (s t : State)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (ops kind) s = decodedEvents (ops kind) t := by
  cases kind <;> simp (config := {decide := true}) [ops,move,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execLogicalShift,execAddSubImm,evalLogical,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC,pc,stack]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup
