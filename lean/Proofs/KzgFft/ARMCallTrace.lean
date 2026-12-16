import Proofs.KzgFft.ARMCallPath

namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

variable {c d : Context} {s t : State} {k : Field} {i : Nat}


theorem call_public (k : Field) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    callEvents k s = callEvents k t ∧ (callEvents k s).length ≤ 6 := by
  rw [callEvents,callEvents]
  cases k <;> simp (config := {decide := true}) [arguments,productArgs_bytes,productArgsOps,diffArgs_bytes,diffArgsOps,sumArgs_bytes,sumArgsOps,doubleArgs_bytes,doubleArgsOps,scaleArgs_bytes,scaleArgsOps,prepared,callAt,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,
    execAddSubShift,execLogicalShift,evalLogical,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,pc,sp]

end Crypto.Kzg.Fft.ARM64
