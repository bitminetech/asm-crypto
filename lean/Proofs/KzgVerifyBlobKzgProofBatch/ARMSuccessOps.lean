import Proofs.KzgVerifyBlobKzgProofBatch.ARMGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)

open Dispatch (Placement)

def status : List Instr := [.moveWide .W64 .MOVZ .x0 0 0]
def ops := status ++ leave .blob
def cpu (s : State) := runDecoded ops s
def log (s : State) := decodedEvents ops s

def checked (p : Placement) := checkStraightLine (Calls.program p) 1428 ops

theorem placed {p : Placement} (placed : p ∈ arm64ShaCalls) :
    checked p = true := by
  have all : (arm64ShaCalls).all (checked) = true := by decide +kernel
  exact List.all_eq_true.mp all p placed

theorem reported (s : State) :
    let u := runDecoded status s
    u.readReg64 .x0 = 0 ∧ u.status = s.status ∧ u.mem = s.mem ∧ u.sp = s.sp ∧ u.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [status,runDecoded,execInstWithSvc,
    execMoveWide,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,RegFile.read,RegFile.write]

theorem length (s : State) : (log s).length = 9 := rfl

#print axioms placed
#print axioms reported
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success
