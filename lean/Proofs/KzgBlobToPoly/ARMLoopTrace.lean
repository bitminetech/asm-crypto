import Proofs.KzgBlobToPoly.ARMTailTrace
import Proofs.KzgBlobToPoly.ARMResult

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.FrFromBytes (parse)

private theorem Iteration.accept_status {base : Word} {c : Invocation base} {s out : State}
    {i : Nat} {events : List InstructionObservation} (progress : Progress c s i)
    (step : Iteration c s out i events) (inside : i < (outputs c).length) :
    out.readReg64 .x0 = 0 := by
  have index := Nat.lt_of_lt_of_le inside (outputs_bounded c)
  have outcome := (congrArg parse (input_preserved index progress.keptInput)).trans (parse_accepts c inside)
  rw [getElem?_pos (outputs c) i inside] at outcome
  rw [step.status, Crypto.Kzg.FrFromBytes.status, outcome]
  rfl

private theorem Iteration.reject_status {base : Word} {c : Invocation base} {s out : State}
    {i : Nat} {events : List InstructionObservation} (progress : Progress c s i)
    (step : Iteration c s out i events) (firstBad : i = (outputs c).length) (index : i < c.n) :
    out.readReg64 .x0 = 10 := by
  have outcome := (congrArg parse (input_preserved index progress.keptInput)).trans (parse_rejects c firstBad index)
  rw [step.status, Crypto.Kzg.FrFromBytes.status, outcome]
  rfl

structure MatchedLoop {base : Word} (c d : Invocation base) (s t a b : State)
    (events : List InstructionObservation) : Prop where
  left : LinkedExecution (imageAt base) s events a
  right : LinkedExecution (imageAt base) t events b
  leftExit : ExitPoint c a
  rightExit : ExitPoint d b
  leftOutput : Progress c a (outputs c).length
  rightOutput : Progress d b (outputs d).length

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4500000 in
theorem loop_matched {base : Word} {c d : Invocation base} (same : SamePublic c d)
    {s t : State} {i : Nat} (left : Cursor c s i) (right : Cursor d t i)
    (progressA : Progress c s i) (progressB : Progress d t i) (validSoFar : i ≤ (outputs c).length) :
    ∃ a b events, MatchedLoop c d s t a b events := by
  have equalLength := congrArg List.length same.outputs
  induction fuel : (outputs c).length - i generalizing s t i with
  | zero =>
    have stopped : i = (outputs c).length := by omega
    have stoppedB := stopped.trans equalLength
    by_cases complete : i = c.n
    · have leftLast : Cursor c s c.n := complete ▸ left
      have rightLast : Cursor d t d.n := (complete.trans same.count) ▸ right
      obtain ⟨a, _, aPath, aExit, _, aMem, aTrace⟩ := exit_on_success leftLast progressA.resources
      obtain ⟨b, _, bPath, bExit, _, bMem, bTrace⟩ := exit_on_success rightLast progressB.resources
      have eq := aTrace.trans ((success_matched same left right complete).trans bTrace.symm)
      rw [← eq] at bPath
      exact ⟨_, _, a, aPath, bPath, aExit, bExit, stopped ▸ progressA.with_memory aMem,
        stoppedB ▸ progressB.with_memory bMem⟩
    · have hi : i < c.n := by have := outputs_bounded c; omega
      have hiB : i < d.n := same.count ▸ hi
      obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
      obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
      have eq := Iteration.matched same left right hi progressA.keptInput progressB.keptInput
        progressA.resources progressB.resources aStep bStep
      have aProgress := progressA.reject aStep stopped hi
      have bProgress := progressB.reject bStep stoppedB hiB
      have aCode := aStep.reject_status progressA stopped hi
      have bCode := bStep.reject_status progressB stoppedB hiB
      obtain ⟨aTail, _, aPath, aExit, _, aMem, aTrace⟩ :=
        exit_on_reject left aStep (aProgress.resources.loaded .wrapper) aCode
      obtain ⟨bTail, _, bPath, bExit, _, bMem, bTrace⟩ :=
        exit_on_reject right bStep (bProgress.resources.loaded .wrapper) bCode
      have stack := (aStep.stack.trans left.stack).trans
        ((congrArg (· - 96#64) same.stack).trans (bStep.stack.trans right.stack).symm)
      have tailEq := aTrace.trans ((failure_matched (aStep.returned.trans bStep.returned.symm)
        stack aCode bCode).trans bTrace.symm)
      have bCombined := bStep.path.append bPath
      rw [← eq, ← tailEq] at bCombined
      exact ⟨_, _, aEvents ++ aTail, aStep.path.append aPath, bCombined, aExit, bExit,
        stopped ▸ aProgress.with_memory aMem, stoppedB ▸ bProgress.with_memory bMem⟩
  | succ rest ih =>
    have inside : i < (outputs c).length := by omega
    have insideB : i < (outputs d).length := equalLength ▸ inside
    have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
    have hiB := Nat.lt_of_lt_of_le insideB (outputs_bounded d)
    obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
    obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
    have eq := Iteration.matched same left right hi progressA.keptInput progressB.keptInput
      progressA.resources progressB.resources aStep bStep
    have aProgress := progressA.accept aStep inside
    have bProgress := progressB.accept bStep insideB
    have aCode := aStep.accept_status progressA inside
    have bCode := bStep.accept_status progressB insideB
    obtain ⟨aTail, _, aPath, aNext, aMem, aTrace⟩ :=
      resume left aStep (aProgress.resources.loaded .wrapper) aCode
    obtain ⟨bTail, _, bPath, bNext, bMem, bTrace⟩ :=
      resume right bStep (bProgress.resources.loaded .wrapper) bCode
    have stack := (aStep.stack.trans left.stack).trans
      ((congrArg (· - 96#64) same.stack).trans (bStep.stack.trans right.stack).symm)
    have tailEq := aTrace.trans ((resume_matched (aStep.returned.trans bStep.returned.symm)
      stack aCode bCode).trans bTrace.symm)
    obtain ⟨outA, outB, events, more⟩ := ih aNext bNext (aProgress.with_memory aMem)
      (bProgress.with_memory bMem) (by omega) (by omega)
    have bCombined := (bStep.path.append bPath).append more.right
    rw [← eq, ← tailEq] at bCombined
    exact ⟨outA, outB, aEvents ++ aTail ++ events, (aStep.path.append aPath).append more.left,
      bCombined, more.leftExit, more.rightExit, more.leftOutput, more.rightOutput⟩

private theorem entry_serial {base : Word} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (decodedEvents enter c.cpu) (entered c.cpu) := by
  have site : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨_, replay, ran⟩ := wrapper_fragment fragments_checked.1 site
    (c.loaded .wrapper) ((enter_effect c).symm ▸ (initialized c).live)
  rwa [replay.decoded_events, enter_effect c] at ran

private theorem leave_serial {base : Word} {c : Invocation base} {s : State}
    (point : ExitPoint c s) (progress : Progress c s (outputs c).length) :
    LinkedExecution (imageAt base) s (decodedEvents leave s) (returned s) := by
  obtain ⟨_, _, _, live, _, _⟩ := Crypto.Kzg.FrPow.ARM64.restore_effect (return_grants point progress)
  obtain ⟨_, replay, ran⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.2
    point.pc (progress.resources.loaded .wrapper) (live.trans point.live)
  rwa [replay.decoded_events] at ran

theorem paired_replay {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    ∃ outA outB events, LinkedExecution (imageAt base) c.cpu events outA ∧
      LinkedExecution (imageAt base) d.cpu events outB := by
  have startA := entry_serial c
  have startB := entry_serial d
  obtain ⟨a, b, body, loop⟩ := loop_matched same (initialized c) (initialized d)
    (progress_start c startA) (progress_start d startB) (Nat.zero_le _)
  have lastA := leave_serial loop.leftExit loop.leftOutput
  have lastB := leave_serial loop.rightExit loop.rightOutput
  have walkA := (startA.append loop.left).append lastA
  have walkB := (startB.append loop.right).append lastB
  rw [← entry_matched same, ← leave_matched same loop.leftExit loop.rightExit loop.leftOutput loop.rightOutput] at walkB
  exact ⟨_, _, _, walkA, walkB⟩

theorem paired {base : Word} {c d : Invocation base} (same : SamePublic c d)
    (envA : c.Environment) (envB : d.Environment) :
    ∃ outA outB events, LinkedSchedule (imageAt base) envA 0 c.cpu events outA ∧
      LinkedSchedule (imageAt base) envB 0 d.cpu events outB := by
  have narrowed : SamePublic c.borrowed d.borrowed :=
    ⟨same.stack, same.output, same.input, same.countPointer, same.count, same.link,
      (borrowed_inputs c).trans (same.encodings.trans (borrowed_inputs d).symm)⟩
  obtain ⟨_, _, _, left, right⟩ := paired_replay narrowed
  obtain ⟨_, outA, runA, _⟩ := restore_schedule c envA left
  obtain ⟨_, outB, runB, _⟩ := restore_schedule d envB right
  exact ⟨outA, outB, _, runA, runB⟩

end Crypto.Kzg.BlobToPoly.ARM64
