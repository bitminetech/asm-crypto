import Proofs.KzgRecoverCellsAndKzgProofs.ARMStart
import Proofs.KzgBatchImages.ARMTrace
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (startCode captureArgs copies start_effect guardPC)
open Crypto.HMACSHA256.ARM64 (frameMem saveCode save_code_events enter_code enteredState
  decodedEvents_append decodedEvents)
open Crypto.Poly1305.ARM64 (subImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

variable {l : Layout} {v : Input} {s t : State}

theorem Entry.startTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (startCode .recover) s = decodedEvents (startCode .recover) t := by
  have eq : startCode .recover = saveCode 96#64 ++ captureArgs .recover := rfl
  rw [eq,decodedEvents_append,decodedEvents_append,
    save_code_events _ _ h.frame.align h.frame.aligned h.frame.write,
    enter_code _ _ h.frame.align h.frame.aligned h.frame.write,
    save_code_events _ _ g.frame.align g.frame.aligned g.frame.write,
    enter_code _ _ g.frame.align g.frame.aligned g.frame.write]
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,enteredState,
    captureArgs,copies,move,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.setPC,State.setMem,pc,sp]

#print axioms Entry.startTrace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
