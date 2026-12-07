import Proofs.BlsFp2Sqrt.ARMReadyOutput

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp fromFp2)
open Crypto.BlsG1Add.ARM64 (boolWord)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure SuccessExit {base : Address} (c : Invocation base) (before : State) : Prop where
  ready : ReturnContext base c.cpu (acceptedExit before)
  stack : (acceptedExit before).sp = (workArea c.cpu).base
  pc : (acceptedExit before).pc = base + 468#64
  live : (acceptedExit before).status = .Running
  status : (acceptedExit before).readReg64 .x0 = 0#64
  value : (readFp2 (acceptedExit before).mem (outputArea c.cpu).base).values = selectedResult c.cpu
  frame : ∀ p, ¬(outputArea c.cpu).Contains p → (acceptedExit before).mem.cells p = before.mem.cells p

private theorem status_projection (s : State) :
    let out := (s.writeReg64 .x0 0#64).setPC (s.pc + 12#64)
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .x0 = 0#64 ∧ out.pc = s.pc + 12#64 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem exit_state (s : State) :
    (acceptedExit s).mem = (acceptWritten s).mem ∧
    (acceptedExit s).sp = (acceptWritten s).sp ∧
    (acceptedExit s).status = (acceptWritten s).status ∧
    (acceptedExit s).readReg64 .x0 = 0#64 ∧
    (acceptedExit s).pc = (acceptWritten s).pc + 12#64 :=
  status_projection (acceptWritten s)

theorem success_exit {base : Address} (c : Invocation base) {s : State}
    (ready : Candidates c s) (h : accepted c.cpu = true) :
    ∃ events, LinkedExecution (imageAt base) s events (acceptedExit s) ∧ SuccessExit c s ∧
      events = ((checkEvent s.pc s.sp :: decodedEvents acceptHead (s.setPC (s.pc+4#64))) ++
        outputSchedule (base+416#64) s.sp (slot c.cpu 2).base (outputArea c.cpu).base 6) ++
          [checkEvent (base+456#64) s.sp, ⟨base+460#64, base+468#64, s.sp, s.sp, []⟩] := by
  obtain ⟨head, path, first⟩ := accept_enter c ready h
  have setup := output_setup c ready h
  have capture := accept_setup s
  have checkedStart : (imageAt base .wrapper).CodeLoaded (acceptStart s).mem :=
    path.keeps_code (ready.next.context.loaded .wrapper)
  have period := output_linked (acceptStart s) setup.perms setup.pc checkedStart
    (capture.live.trans ready.next.live) capture.counter 6 (by decide)
  have schedule : outputSchedule (acceptStart s).pc (acceptStart s).sp
      (sourceArea (acceptStart s)).base (destinationArea (acceptStart s)).base 6 =
    outputSchedule (base+416#64) s.sp (slot c.cpu 2).base (outputArea c.cpu).base 6 := by
    rw [setup.pc, capture.stack, setup.inputPtr, setup.outputPtr]
  have ran := output_loop (acceptStart s) setup.perms capture.counter 6 (by decide)
  have atWrite : (acceptWritten s).pc = base + 456#64 := by
    exact ran.pc.trans (by rw [if_pos (by decide : (6 : Nat) = 6), setup.pc, BitVec.add_assoc]; rfl)
  obtain ⟨exitMem, exitStack, exitLive, exitStatus, exitPC⟩ := exit_state s
  have awake : (acceptWritten s).status = .Running := ran.live.trans (capture.live.trans ready.next.live)
  have beforeLeave : LinkedExecution (imageAt base) s
      (head ++ outputSchedule (acceptStart s).pc (acceptStart s).sp
        (sourceArea (acceptStart s)).base (destinationArea (acceptStart s)).base 6) (acceptWritten s) :=
    path.append period
  have checkedEnd : (imageAt base .wrapper).CodeLoaded (acceptWritten s).mem :=
    beforeLeave.keeps_code (ready.next.context.loaded .wrapper)
  obtain ⟨footer, ending, exitEvents⟩ := accept_leave (s := acceptWritten s) atWrite checkedEnd awake
  have run : LinkedExecution (imageAt base) s _ (acceptedExit s) := beforeLeave.append ending
  have stack : (acceptWritten s).sp = s.sp := ran.sp.trans capture.stack
  have frame (p : Address) (out : ¬(outputArea c.cpu).Contains p) :
      (acceptedExit s).mem.cells p = s.mem.cells p := by
    have bound := written_frame setup.perms 6 (by decide) p (fun inside => out (setup.outputPtr ▸ inside))
    exact (congrArg (fun m : Arm64.Memory => m.cells p) (exitMem.trans ran.memory)).trans
      (bound.trans (congrArg (fun m : Arm64.Memory => m.cells p) capture.memory))
  have context : ReturnContext base c.cpu (acceptedExit s) :=
    ⟨run.keeps_code (ready.next.context.loaded .wrapper),
      fun p a => keeps_read run p 1 (ready.next.context.read p a),
      fun p saved => (frame p (fun h => c.stackOutput p ⟨saved_inside c p saved, h⟩)).trans
        (ready.next.context.saved p saved)⟩
  have finalValue : (readFp2 (acceptedExit s).mem (outputArea c.cpu).base).values = selectedResult c.cpu := by
    exact (congrArg (fun m => (readFp2 m (outputArea c.cpu).base).values) exitMem).trans
      (output_value c ready setup ran)
  refine ⟨_, run, ⟨context, exitStack.trans (stack.trans ready.next.pointers.work), ?_, exitLive.trans awake,
    exitStatus, finalValue, frame⟩, ?_⟩
  · rw [exitPC, atWrite, BitVec.add_assoc]
    rfl
  · rw [first, schedule, exitEvents, atWrite, stack, BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.BlsFp2Sqrt.ARM64
