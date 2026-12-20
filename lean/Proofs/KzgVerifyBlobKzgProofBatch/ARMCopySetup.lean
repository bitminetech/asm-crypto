import Proofs.KzgVerifyBlobKzgProofBatch.ARMCopyTrace

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def offset (proof : Bool) : Nat := if proof then 516 else 452
def source (proof : Bool) := if proof then Reg.x22 else Reg.x21
def ops (proof : Bool) : List Instr :=
  [.moveWide .W64 .MOVZ .x9 48 0,.dataProc3 .W64 .MADD .x9 .x26 .x9 (source proof)]

theorem linked (proof : Bool) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) (offset proof) (ops proof) = true := by
  have all : arm64ShaCalls.all (fun q =>
    checkStraightLine (Calls.program q) (offset proof) (ops proof)) = true := by
    cases proof <;> decide +kernel
  exact List.all_eq_true.mp all p profile

theorem effect (proof : Bool) (s : State) :
    let u := runDecoded (ops proof) s
    u.readReg64 .x9 = s.readReg64 .x26 * 48#64 + s.readReg64 (source proof) ∧
    u.readReg64 .x28 = s.readReg64 .x28 ∧ u.pc = s.pc + 8#64 ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = s.status := by
  cases proof <;> simp (config := {decide := true}) [ops,source,runDecoded,execInstWithSvc,execMoveWide,
    execDataProc3,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,BitVec.mul_comm,BitVec.add_comm]
  all_goals bv_omega

theorem same_trace (proof : Bool) (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (ops proof) s = decodedEvents (ops proof) t := by
  simp [ops,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execMoveWide,
    execDataProc3,State.advancePC,pc,sp]

#print axioms linked
#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup
