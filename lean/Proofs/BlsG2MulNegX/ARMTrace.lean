import Proofs.BlsG2MulNegX.ARMFrame
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace Crypto.BlsG2MulNegX.ARM64
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState save_code_events
  restore_code_events enter_code decodedEvents_length)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame RegisterFrame)

structure Same (s t : State) : Prop where
  stack : s.sp = t.sp
  src : point s = point t
  posEq : pos s = pos t
  negEq : neg s = neg t
  link : s.readReg64 .lr = t.readReg64 .lr

variable {base : Word} {c d : Invocation base} {s t : State}

theorem head_public (same : Same c.cpu d.cpu) : headEvents c.cpu = headEvents d.cpu := by
  have a := start_effect c.cpu c.aligned c.frame_aligned c.saves
  have b := start_effect d.cpu d.aligned d.frame_aligned d.saves
  unfold headEvents
  refine congrArg₂ (fun a b : List Crypto.ARM64.Imported.InstructionObservation => a ++ b) ?_ ?_
  · unfold start
    rw [decodedEvents_append,decodedEvents_append,save_code_events _ _ c.aligned c.frame_aligned c.saves,
      save_code_events _ _ d.aligned d.frame_aligned d.saves,enter_code _ _ c.aligned c.frame_aligned c.saves,
      enter_code _ _ d.aligned d.frame_aligned d.saves]
    simp (config := {decide := true}) [c.pc,d.pc,same.stack,decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.write,enteredState]
  · simp (config := {decide := true}) [mulJump,instructionObservation,dataAccesses,execInstWithSvc,State.writeReg64,State.setPC,a.stack,b.stack,same.stack,a.pc,b.pc,c.pc,d.pc]

theorem middle_public (pc : s.pc = t.pc) (stack : s.sp = t.sp) : middleEvents s = middleEvents t := by
  simp (config := {decide := true}) [middleEvents,middle,negJump,decodedEvents,instructionObservation,dataAccesses,runDecoded,
    execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.write,pc,stack]

theorem finish_public (a : ExitReady c s) (b : ExitReady d t) (same : Same c.cpu d.cpu) :
    decodedEvents finish s = decodedEvents finish t := by
  have ls : s.mem.read64 (s.sp+8#64) = c.cpu.readReg64 .lr := a.saved 1
  have lt : t.mem.read64 (t.sp+8#64) = d.cpu.readReg64 .lr := b.saved 1
  unfold finish
  rw [restore_code_events _ _ (by change ((s.sp &&& 15#64) == 0#64) = true; rw [a.stack,c.frame_aligned];rfl) a.readable,
      restore_code_events _ _ (by change ((t.sp &&& 15#64) == 0#64) = true; rw [b.stack,d.frame_aligned];rfl) b.readable,
      ls,lt,same.link,a.stack,b.stack,same.stack,a.pc,b.pc]

theorem head_length (s : State) : (headEvents s).length = 12 := by
  rw [headEvents,List.length_append,decodedEvents_length];rfl

theorem middle_length (s : State) : (middleEvents s).length = 3 := by
  rw [middleEvents,List.length_append,decodedEvents_length];rfl

theorem finish_length (s : State) : (decodedEvents finish s).length = 7 := by
  rw [decodedEvents_length];rfl

#print axioms head_public
#print axioms middle_public
#print axioms finish_public
end Crypto.BlsG2MulNegX.ARM64
