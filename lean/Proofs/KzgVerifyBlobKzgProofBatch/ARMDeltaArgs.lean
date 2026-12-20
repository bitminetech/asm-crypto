import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def Granted (first : Bool) (s : State) :=
  first = true → s.spAligned = true ∧ s.mem.canRead (s.sp+24#64) 8 = true

def arg0 (first : Bool) (s : State) :=
  if first then s.mem.read64 (s.sp+24#64) + (s.readReg64 .x26 <<< 5)
  else s.readReg64 .x28 + 464#64
def arg1 (first : Bool) (s : State) :=
  if first then s.readReg64 .x28 + 464#64 else s.readReg64 .x28

theorem effect (first : Bool) (s : State) (access : Granted first s) :
    let t := runDecoded (ops first) s
    t.readReg64 .x0 = arg0 first s ∧ t.readReg64 .x1 = arg1 first s ∧

    t.pc = s.pc + BitVec.ofNat 64 (size first) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  cases first
  case' true =>
    obtain ⟨align,a⟩ := access rfl
    simp [State.spAligned] at align
  all_goals simp (config := {decide := true}) [*,runDecoded,ops,size,Calculate.indexed,arg0,arg1,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc]

open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem same_trace (first : Bool) (s t : State) (a : Granted first s) (b : Granted first t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (ops first) s = decodedEvents (ops first) t := by
  cases first
  case' true =>
    obtain ⟨align,rd⟩ := a rfl
    obtain ⟨align',rd'⟩ := b rfl
    simp [State.spAligned] at align align'
    rw [stack] at rd
  all_goals simp (config := {decide := true}) [*,ops,Calculate.indexed,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubShift,execAddSubImm,
    evalAddSub,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,State.writeReg,State.writeReg64,State.advancePC,State.spAligned,BitVec.add_assoc]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs
