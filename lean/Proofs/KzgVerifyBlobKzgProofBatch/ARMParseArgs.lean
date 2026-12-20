import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall
import Proofs.KzgVerifyBlobKzgProof.ARMArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def ops : List Instr :=
  [move .x2 .x23, .addSubShift .W64 .ADD .x0 .x20 .x26 .LSL 17, .adr false .x1 6844]
def call : Call := (264,"crypto_kzg_blob_to_poly",-6176)

theorem linked {p : Placement} (placed : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) 252 ops = true ∧ call ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checkStraightLine (Calls.program q) 252 ops) = true := by
    decide +kernel
  exact ⟨List.all_eq_true.mp all p placed,by decide +kernel⟩

theorem effect (s : State) :
    let t := runDecoded ops s
    t.readReg64 .x0 = s.readReg64 .x20 + (s.readReg64 .x26 <<< 17) ∧
    t.readReg64 .x1 = s.pc + 6852#64 ∧ t.readReg64 .x2 = s.readReg64 .x23 ∧
    t.pc = s.pc + 12#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp (config := {decide := true}) [ops,move,runDecoded,execInstWithSvc,execAddSubShift,
    evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc]

theorem same_trace (s t : State) (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents ops s = decodedEvents ops t := by
  simp (config := {decide := true}) [ops,move,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubShift,evalAddSub,execLogicalShift,evalLogical,State.writeReg,
    State.writeReg64,State.advancePC,pc,stack]

#print axioms linked
#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
