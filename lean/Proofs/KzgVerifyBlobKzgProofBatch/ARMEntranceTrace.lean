import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceSave

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.HMACSHA256.ARM64 (frameMem saveCode save_code_events enter_code enteredState decodedEvents_append)
open Crypto.Poly1305.ARM64 (subImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Kzg.BatchImages.ARM64 (captureArgs)

variable {ctx : Context} {s t : State}

theorem Save.trace (h : Save ctx s) (g : Save ctx t)
    (stack : s.sp = t.sp)
    (blob : s.readReg64 .x1 = t.readReg64 .x1) :
    log .save s = log .save t := by
  have pc := h.pc.trans g.pc.symm
  have eq : block .save = saveCode 96#64 ++ (subImm .sp .sp 80 :: captureArgs .blob) := rfl
  rw [log,log,eq,decodedEvents_append,decodedEvents_append,
    save_code_events _ _ h.aligned h.savedAligned h.write,enter_code _ _ h.aligned h.savedAligned h.write,
    save_code_events _ _ g.aligned g.savedAligned g.write,enter_code _ _ g.aligned g.savedAligned g.write]
  have a := h.read
  have b := g.read
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,enteredState,subImm,
    captureArgs,move,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.setPC,State.setMem,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,execAddSubImm,evalAddSub,pc,stack] at a b blob ⊢
  rw [blob] at a
  simp [a,b,blob]

#print axioms Save.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
