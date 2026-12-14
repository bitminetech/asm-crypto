import Proofs.HKDFSHA256.ARM64ExpandProfileTrace
import Proofs.HKDFSHA256.ARM64ExpandExecution

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

/-- One trace certificate for each completed block, including the seed
prefix at iteration zero. It is independent of the caller's concrete grants. -/
inductive ProfileLoopTrace {fast os base} (a : ProfileInvocation fast os base) :
    Nat → List InstructionObservation → Prop where
  | seed {head trace} (before : ProfileSeedTrace a head trace) : ProfileLoopTrace a 0 trace
  | step {head iteration first next}
      (pre : ProfileLoopTrace a iteration first)
      (body : ProfileBlockObservations fast os base a.buffers a.state.cpu head a.prk a.info a.length iteration next) :
      ProfileLoopTrace a (iteration + 1) (first ++ next)

theorem ProfileLoopTrace.same_trace {fast os base} {a b : ProfileInvocation fast os base}
    {i xs ys} (left : ProfileLoopTrace a i xs) (right : ProfileLoopTrace b i ys)
    (same : a.Public b) (success : a.status = 0) : xs = ys := by
  induction left generalizing ys with
  | seed l =>
    cases right with
    | seed r => exact l.same_trace r same success
  | step _ body ih =>
    cases right with
    | step first next =>
      rw [ih first, body.same_trace next same.1 (congrArg (· - 192#64) same.2.1)]

private theorem same_exit_trace {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (atA : (loopGuard a).pc = (loopGuard b).pc)
    (liveA : a.status = .Running) (liveB : b.status = .Running) :
    rangeEvents expand 0xe8 2 a ++ rangeEvents expand 0x1e0 1 (loopGuard a) =
      rangeEvents expand 0xe8 2 b ++ rangeEvents expand 0x1e0 1 (loopGuard b) := by
  have branch := expand_loop_guard_trace pc sp atA liveA liveB
  have zero (s : Arm64.State) :
      runRange expand 0x1e0 1 s = some ((s.writeReg64 .x0 0#64).setPC (s.pc + 4#64)) := by
    have h : decodeRange expand 0x1e0 1 = some [.moveWide .W64 .MOVZ .x0 0#16 0] := by decide +kernel
    rw [runRange, h]
    rfl
  have status := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (zero (loopGuard a)) (zero (loopGuard b)) liveA liveB atA sp (by simp [RegistersAgree])).1
  rw [branch, status]


inductive ProfileObserved {fast os base} (a : ProfileInvocation fast os base) :
    List InstructionObservation → Prop where
  | failure (failed : a.status ≠ 0) :
      ProfileObserved a (preflightEvents a.buffers a.state.cpu a.info a.length ++
        frameReturnEvents (routineAddress base expand + 0x1e4#64) (localStack a.state.cpu) 192#64
          (a.state.cpu.readReg64 .lr))
  | success {head steps}
      (ok : a.status = 0)
      (path : ProfileLoopTrace a (hkdfBlockCount a.length) steps)
      (inv : LoopInvariant base a.buffers a.state.cpu head a.prk a.info a.length (hkdfBlockCount a.length)) :
      ProfileObserved a (steps ++ ((rangeEvents expand 0xe8 2 head ++ rangeEvents expand 0x1e0 1 (loopGuard head)) ++
        frameReturnEvents (routineAddress base expand + 0x1e4#64) (localStack a.state.cpu) 192#64
          (a.state.cpu.readReg64 .lr)))

theorem ProfileObserved.last_return {fast os base} {a : ProfileInvocation fast os base}
    {trace} (observed : ProfileObserved a trace) :
    trace.getLast? = (frameReturnEvents (routineAddress base expand + 0x1e4#64)
      (localStack a.state.cpu) 192#64 (a.state.cpu.readReg64 .lr)).getLast? := by
  cases observed <;> simp only [List.getLast?_append, Option.some_or, frameReturnEvents,
    List.getLast?_cons_cons, List.getLast?_singleton]

theorem ProfileObserved.same_trace {fast os base} {a b : ProfileInvocation fast os base}
    {xs ys} (left : ProfileObserved a xs) (right : ProfileObserved b ys) (same : a.Public b) :
    xs = ys := by
  have status := ProfileInvocation.sameStatus same
  have stack : localStack a.state.cpu = localStack b.state.cpu := congrArg (· - 192#64) same.2.1
  have link := same.2.2
  cases left with
  | failure fail =>
    cases right with
    | failure fail' => rw [ProfileInvocation.same_preflight same, stack, link]
    | success ok _ _ => exact (fail (status.trans ok)).elim
  | @success headA stepsA ok path inv =>
    cases right with
    | failure fail => exact (fail (status.symm.trans ok)).elim
    | @success headB stepsB ok' other next =>
      have common : hkdfBlockCount a.length = hkdfBlockCount b.length := congrArg hkdfBlockCount same.1.length
      have steps := path.same_trace (common.symm ▸ other) same ok
      have room := expand_room_of_success (show expandStatus a.buffers a.prk a.info a.length = 0 from ok)
      have room' := expand_room_of_success (show expandStatus b.buffers b.prk b.info b.length = 0 from ok')
      have leftPC : (loopGuard headA).pc = routineAddress base expand + 0x1e0#64 := by
        simpa only [lt_irrefl, if_false] using inv.guard_path room (Nat.le_refl _)
      have rightPC : (loopGuard headB).pc = routineAddress base expand + 0x1e0#64 := by
        simpa only [lt_irrefl, if_false] using next.guard_path room' (Nat.le_refl _)
      have ending := same_exit_trace (inv.pc.trans next.pc.symm)
        (inv.sp.trans (stack.trans next.sp.symm)) (leftPC.trans rightPC.symm) inv.live next.live
      rw [steps, ← List.append_assoc, ending, List.append_assoc, stack, link]

theorem ProfileInvocation.observed {fast os base} (a : ProfileInvocation fast os base) :
    ∃ out trace, a.Path a.state trace out ∧ a.result out ∧ ProfileObserved a trace := by
  by_cases success : a.status = 0
  · have room := expand_room_of_success (show expandStatus a.buffers a.prk a.info a.length = 0 from success)
    obtain ⟨head, _, front, images, inv, ⟨seed⟩⟩ := a.seed success
    have reach (iteration : Nat) (within : iteration ≤ hkdfBlockCount a.length) :
        ∃ state trace, a.Path a.state trace state ∧ ExpandImages fast os base state.cpu.mem ∧
          LoopInvariant base a.buffers a.state.cpu state.cpu a.prk a.info a.length iteration ∧
          ProfileLoopTrace a iteration trace := by
      induction iteration with
      | zero => exact ⟨head, _, front, images, inv, .seed seed⟩
      | succ i ih =>
        obtain ⟨beg, _, path, current, fields, earlier⟩ := ih (by omega)
        obtain ⟨next, _, step, nextImages, nextFields, ⟨block⟩⟩ :=
          a.caller.expand_block room beg path.grants current fields (by omega)
        exact ⟨next, _, path.append step, nextImages, nextFields, .step earlier block⟩
    obtain ⟨last, _, path, loaded, fields, shape⟩ := reach (hkdfBlockCount a.length) (Nat.le_refl _)
    obtain ⟨out, _, tail, _, result, tailShape⟩ :=
      a.caller.localMemory.leave_loop room path.grants loaded.wrapper fields success
    exact ⟨⟨out, last.fpcr⟩, _, path.append (.localSteps tail loaded.wrapper), result, tailShape.symm ▸ .success success shape fields⟩
  · obtain ⟨out, _, ran, _, result, shape⟩ := a.caller.localMemory.failure_execution success
    exact ⟨⟨out, a.state.fpcr⟩, _, .localSteps ran a.caller.loaded, result, shape.symm ▸ .failure success⟩

end Crypto.HKDFSHA256.ARM64
