import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def offset (reduce : Bool) : Nat := if reduce then 572 else 560
def call (reduce : Bool) : Call :=
  if reduce then (580,"crypto_kzg_fr_from_digest",-7744) else (568,"crypto_sha256",19696)

def ops (reduce : Bool) : List Instr :=
  if reduce then [.addSubImm .W64 .ADD .x1 .x23 128 true,move .x0 .x28]
  else [move .x0 .x27,move .x1 .x28]

def checked (p : Placement) (reduce : Bool) :=
  checkStraightLine (Calls.program p) (offset reduce) (ops reduce)

theorem linked (reduce : Bool) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p reduce = true ∧ call reduce ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checked q reduce) = true := by cases reduce <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases reduce <;> decide +kernel⟩

def arg0 (reduce : Bool) (s : State) := s.readReg64 (if reduce then .x28 else .x27)
def arg1 (reduce : Bool) (s : State) := if reduce then s.readReg64 .x23 + 524288#64 else s.readReg64 .x28

theorem effect (reduce : Bool) (s : State) :
    let t := runDecoded (ops reduce) s
    t.readReg64 .x0 = arg0 reduce s ∧ t.readReg64 .x1 = arg1 reduce s ∧
    t.pc = s.pc + 8#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  cases reduce <;> simp (config := {decide := true}) [runDecoded,ops,move,arg0,arg1,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,
    evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc]

open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem same_trace (reduce : Bool) (s t : State) (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (ops reduce) s = decodedEvents (ops reduce) t := by
  cases reduce <;> simp (config := {decide := true}) [ops,move,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execLogicalShift,execAddSubImm,evalLogical,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC,pc,stack]

#print axioms same_trace
#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs
