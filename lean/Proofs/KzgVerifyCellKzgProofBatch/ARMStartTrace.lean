import Proofs.KzgVerifyCellKzgProofBatch.ARMRoute
import Proofs.KzgBatchImages.ARMTrace
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance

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
    decodedEvents (startCode .cell) s = decodedEvents (startCode .cell) t := by
  have ptr := h.keys.trans g.keys.symm
  have eq : startCode .cell = saveCode 96#64 ++ (subImm .sp .sp 144 :: captureArgs .cell) := rfl
  rw [eq,decodedEvents_append,decodedEvents_append,
    save_code_events _ _ h.frame.align h.frame.aligned h.frame.write,
    enter_code _ _ h.frame.align h.frame.aligned h.frame.write,
    save_code_events _ _ g.frame.align g.frame.aligned g.frame.write,
    enter_code _ _ g.frame.align g.frame.aligned g.frame.write]
  have a := h.frame.list (by intro e; cases e)
  have b := g.frame.list (by intro e; cases e)
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,enteredState,subImm,
    captureArgs,copies,move,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.setPC,State.setMem,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,execAddSubImm,evalAddSub,pc,sp] at a b ptr ⊢
  rw [ptr] at a
  simp [a,b,ptr]

#print axioms Entry.startTrace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
