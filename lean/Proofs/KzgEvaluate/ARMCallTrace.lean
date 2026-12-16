import Proofs.KzgEvaluate.ARMCallPath

namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

variable {c d : Context} {s t : State} {k : Site} {i : Nat}


theorem call_public (k : Site) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    callEvents k s = callEvents k t ∧ (callEvents k s).length ≤ 6 := by
  rw [callEvents,callEvents]
  cases k <;> simp (config := {decide := true}) [arguments,subArgs_bytes,subArgsOps,batchArgs_bytes,batchArgsOps,scaleArgs_bytes,scaleArgsOps,weightArgs_bytes,weightArgsOps,addArgs_bytes,addArgsOps,powerArgs_bytes,powerArgsOps,minusArgs_bytes,minusArgsOps,factorArgs_bytes,factorArgsOps,finishArgs_bytes,finishArgsOps,prepared,callAt,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,
    execAddSubShift,execLogicalShift,evalLogical,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,pc,sp]

end Crypto.Kzg.Evaluate.ARM64
