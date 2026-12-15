import Proofs.KzgBatchInverse.ARMCallPath

namespace Crypto.Kzg.BatchInverse.ARM64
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

theorem Cursor.call_public (h : Cursor c i (startPC k) s) (g : Cursor d i (startPC k) t)
    (same : Public c d) :
    callEvents k s = callEvents k t ∧ (callEvents k s).length ≤ 4 := by
  have pc := h.pc.trans (by rw [same.base];exact g.pc.symm : c.base + BitVec.ofNat 64 (startPC k) = t.pc)
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  rw [callEvents,callEvents,arg_bytes]
  cases k <;> simp (config := {decide := true}) [argCode,prepared,callAt,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.writeReg64,State.advancePC,State.setPC,pc,sp]

end Crypto.Kzg.BatchInverse.ARM64
