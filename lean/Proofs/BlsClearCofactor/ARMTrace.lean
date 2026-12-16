import Proofs.BlsClearCofactor.ARMCursor

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Arm64
open Crypto.ARM64.Imported (dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append enteredState save_code_events
  restore_code_events enter_code decodedEvents_length)
open Crypto.Poly1305.ARM64 (run_append)

structure Same (s t : State) : Prop where
  stack : s.sp = t.sp
  src : s.readReg64 .x0 = t.readReg64 .x0
  work : s.readReg64 .x1 = t.readReg64 .x1
  dst : s.readReg64 .x2 = t.readReg64 .x2
  link : s.readReg64 .lr = t.readReg64 .lr

variable {base : Word} {c d : Invocation base} {s t : State} {e f : Trace}

theorem Same.loc_eq {a b : State} (h : Same a b) : loc a = loc b := by
  simp only [loc,h.src,h.work,h.dst]

theorem start_public (same : Same c.cpu d.cpu) :
    decodedEvents start c.cpu = decodedEvents start d.cpu := by
  unfold start
  rw [decodedEvents_append,decodedEvents_append,save_code_events _ _ c.aligned c.frame_aligned c.saves,
    save_code_events _ _ d.aligned d.frame_aligned d.saves,enter_code _ _ c.aligned c.frame_aligned c.saves,
    enter_code _ _ d.aligned d.frame_aligned d.saves]
  simp (config := {decide := true}) [c.pc,d.pc,same.stack,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,RegFile.write,enteredState]

theorem finish_public (a : ExitReady c s) (b : ExitReady d t) (same : Same c.cpu d.cpu) :
    decodedEvents finish s = decodedEvents finish t := by
  have ls : s.mem.read64 (s.sp+8#64) = c.cpu.readReg64 .lr := a.saved 1
  have lt : t.mem.read64 (t.sp+8#64) = d.cpu.readReg64 .lr := b.saved 1
  rw [a.stack,same.stack] at ls
  rw [b.stack] at lt
  change instructionObservation (.moveWide .W64 .MOVZ .x0 0 0) s ::
      decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) (zero s) =
    instructionObservation (.moveWide .W64 .MOVZ .x0 0 0) t ::
      decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) (zero t)
  rw [restore_code_events (zero s) 96#64 (by change ((s.sp &&& 15#64) == 0#64) = true; rw [a.stack,c.frame_aligned];rfl) a.readable,
      restore_code_events (zero t) 96#64 (by change ((t.sp &&& 15#64) == 0#64) = true; rw [b.stack,d.frame_aligned];rfl) b.readable]
  simp (config := {decide := true}) [zero,runDecoded,instructionObservation,dataAccesses,execInstWithSvc,
    execMoveWide,State.writeReg64,State.writeReg,State.advancePC,ls,lt,same.link,a.stack,b.stack,
    same.stack,a.pc,b.pc]

theorem Stage.public {n : Site} (a : Stage c n s e) (b : Stage d n t f) (same : Same c.cpu d.cpu) :
    Public (op n).callee s t := by
  refine public_args (a.nested.pc.trans b.nested.pc.symm) ?_ (a.link.trans b.link.symm) a.args ?_
  · rw [a.nested.sp,b.nested.sp,same.stack]
  · rw [same.loc_eq];exact b.args

theorem Cursor.exit (a : Cursor c 12 s e) : ExitReady c s :=
  ⟨stable a.path a.outside,a.pc,a.stack,a.live,a.frameEq⟩

#print axioms finish_public
end Crypto.BlsClearCofactor.ARM64
