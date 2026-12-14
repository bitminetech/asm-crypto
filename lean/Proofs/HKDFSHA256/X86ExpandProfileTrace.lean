import Proofs.HKDFSHA256.X86ExpandProfileObserved

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 8500000

theorem ProfileInvocation.status_public {fast os base} {a b : ProfileInvocation fast os base} (same : a.Public b) :
    expandStatus a.buffers a.prk a.info a.length = expandStatus b.buffers b.prk b.info b.length := by
  have p := same.1
  simp only [expandStatus, hkdfExpand, hkdfExpandScratchRequired, p.length, p.scratchCapacity, p.outputCapacity, p.infoCount]
  by_cases long : hkdfMaxLength < b.length
  · simp only [if_pos long, HkdfExpandResult.status]
  · by_cases small : b.buffers.scratch.bytes < 129 + b.info.bytes.size ∨
        b.buffers.output.bytes < hkdfExpandOutputRequired b.length
    · simp only [if_neg long, if_pos small, HkdfExpandResult.status]
    · simp only [if_neg long, if_neg small, HkdfExpandResult.status]

theorem ProfileInvocation.preflight_public {fast os base} {a b : ProfileInvocation fast os base} (same : a.Public b) :
    preflightEvents base a.buffers (a.state.regs.get .rsp) a.info.bytes.size a.length =
      preflightEvents base b.buffers (b.state.regs.get .rsp) b.info.bytes.size b.length := by
  have p := same.1
  simp only [preflightEvents, lengthTrace, scratchTrace, spaceTrace, capacityTrace, p.length, p.scratchCapacity,
    p.outputCapacity, p.lengthAddress, p.infoAddress, p.scratchAddress, p.outputAddress, p.infoCount, same.2.1] <;> rfl

theorem ProfileSeedTrace.same_trace {fast os base} {a b : ProfileInvocation fast os base} {xs ys}
    (left : ProfileSeedTrace a xs) (right : ProfileSeedTrace b ys) (same : a.Public b) (ok : a.status = 0) :
    xs = ys := by
  have p := same.1
  have stack : localStack a.state = localStack b.state := congrArg (· - 152#64) same.2.1
  have atA := left.preflight.next
  have atB := right.preflight.next
  have rightOK : expandStatus b.buffers b.prk b.info b.length = 0 :=
    (ProfileInvocation.status_public same).symm.trans ok
  change expandStatus a.buffers a.prk a.info a.length = 0 at ok
  rw [ok] at atA
  rw [rightOK] at atB
  have argsA := make_key_arguments (base := base) atA.2.1 left.preflight.sp left.preflight.live left.preflight.direction
  have argsB := make_key_arguments (base := base) atB.2.1 right.preflight.sp right.preflight.live right.preflight.direction
  have keys := left.keyPath.same_trace right.keyPath
    ⟨by rw [argsA.sp, argsB.sp, stack], by rw [argsA.input, argsB.input, p.prkAddress],
      by rw [argsA.output, argsB.output, stack], p.prkOffset, p.prkCount⟩
  have calls : rangeEvents keyCallCode left.checked = rangeEvents keyCallCode right.checked := by
    rw [key_call_events _ left.preflight.live, key_call_events _ right.preflight.live, atA.1, atB.1,
      left.preflight.sp, right.preflight.sp, stack]
  have copies : left.copyObs = right.copyObs := by
    rw [left.copyShape, right.copyShape, info_events _ left.keyResult.live, info_events _ right.keyResult.live,
      left.keyResult.pc, right.keyResult.pc, left.keyResult.infoPtr, right.keyResult.infoPtr,
      p.infoAddress, p.scratchAddress, p.infoOffset, p.infoCount]
  have counters : rangeEvents seedCounterCode (seedHeaderState left.copied) =
      rangeEvents seedCounterCode (seedHeaderState right.copied) := by
    have pc : (seedHeaderState left.copied).rip = (seedHeaderState right.copied).rip :=
      congrArg (· + 25#64) (left.copyResult.pc.trans right.copyResult.pc.symm)
    have sp : (seedHeaderState left.copied).regs.get .rsp = (seedHeaderState right.copied).regs.get .rsp := by
      simpa (config := {decide := true}) only [seedHeaderState, Regs.get_set_ne] using
        left.copyResult.sp.trans (stack.trans right.copyResult.sp.symm)
    have liveA : (seedHeaderState left.copied).ms = none := left.copyResult.live
    have liveB : (seedHeaderState right.copied).ms = none := right.copyResult.live
    rw [seed_counter_events _ liveA, seed_counter_events _ liveB, pc, sp]
  have seeds : left.seedObs = right.seedObs := by
    rw [left.seedShape, right.seedShape, seed_header_events _ left.copyResult.live, seed_header_events _ right.copyResult.live,
      left.copyResult.pc, right.copyResult.pc, left.copyResult.output, right.copyResult.output,
      left.copyResult.scratch, right.copyResult.scratch, p.outputAddress, p.scratchAddress, counters]
  rw [left.traceShape, right.traceShape, ProfileInvocation.preflight_public same, keys, calls, copies, seeds]

theorem ProfileBlockTrace.same_trace {fast os base} {a b : ProfileInvocation fast os base}
    {headA headB i xs ys} (left : ProfileBlockTrace a headA i xs) (right : ProfileBlockTrace b headB i ys)
    (invA : LoopInvariant base a.buffers a.state headA a.prk a.info a.length i)
    (invB : LoopInvariant base b.buffers b.state headB b.prk b.info b.length i)
    (same : a.Public b) (stack : localStack a.state = localStack b.state) : xs = ys := by
  have input := left.inputTrace.same_trace right.inputTrace invA invB same.1 stack
  have argsA := finish_arguments (base := base)
    ((left.formatted.kept .r12 (by decide) (by decide) (by decide)).trans invA.scratch)
    left.formatted.sp left.formatted.live left.formatted.df
  have argsB := finish_arguments (base := base)
    ((right.formatted.kept .r12 (by decide) (by decide) (by decide)).trans invB.scratch)
    right.formatted.sp right.formatted.live right.formatted.df
  have arguments : FinishPublic (expandFinishState base left.message) (expandFinishState base right.message)
      (hkdfBlockInner a.prk a.info i a.buffers.scratch.bytes) (hkdfBlockInner b.prk b.info i b.buffers.scratch.bytes) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [argsA.sp, argsB.sp, stack]
    · rw [argsA.input, argsB.input, same.1.scratchAddress]
    · rw [argsA.key, argsB.key, stack]
    · rw [argsA.output, argsB.output, stack]
    · rfl
    · rw [hkdfBlockInner_size, hkdfBlockInner_size, same.1.infoCount]
  have calls : rangeEvents finishCallCode left.message = rangeEvents finishCallCode right.message := by
    rw [finish_call_events _ left.formatted.live, finish_call_events _ right.formatted.live,
      left.formatted.pc, right.formatted.pc, left.formatted.sp, right.formatted.sp, stack]
  have output := left.copyTrace.same_trace right.copyTrace same.1.length same.1.outputAddress stack
    (left.digest.pc.trans right.digest.pc.symm) (left.digest.sp.trans (stack.trans right.digest.sp.symm))
    left.digest.live right.digest.live
  obtain ⟨inner, outer⟩ := left.body.same_nested_trace right.body arguments
  rw [left.traceShape, right.traceShape, input, output, calls, inner, outer]
  simp only [finishProfileFront, finishProfileMiddle, finishProfileTail, finishAfterPrologue,
    arguments.stack, arguments.key]

theorem ProfileLoopTrace.same_trace {fast os base} {a b : ProfileInvocation fast os base}
    {i xs ys} (left : ProfileLoopTrace a i xs) (right : ProfileLoopTrace b i ys)
    (same : a.Public b) (ok : a.status = 0) : xs = ys := by
  induction left generalizing ys with
  | seed l =>
    cases right with
    | seed r => exact l.same_trace r same ok
  | step _ lInv leftBody ih =>
    cases right with
    | step other rInv rightBody =>
      rw [ih other, leftBody.same_trace rightBody lInv rInv same (congrArg (· - 152#64) same.2.1)]

private theorem exit_agree {a b : Cpu} (liveA : a.ms = none) (liveB : b.ms = none)
    (pc : a.rip = b.rip) (sp : a.regs.get .rsp = b.regs.get .rsp)
    (zeroPC : (loopState a).rip = (loopState b).rip) :
    rangeEvents loopCode a ++ rangeEvents successCode (loopState a) =
      rangeEvents loopCode b ++ rangeEvents successCode (loopState b) := by
  rw [loop_events a liveA, loop_events b liveB, pc, sp]
  change _ ++ [((loopState a).rip, successCode[0]!, [])] = _ ++ [((loopState b).rip, successCode[0]!, [])]
  rw [zeroPC]

theorem ProfileObserved.same_trace {fast os base} {a b : ProfileInvocation fast os base}
    {xs ys} (left : ProfileObserved a xs) (right : ProfileObserved b ys) (same : a.Public b) : xs = ys := by
  have status := ProfileInvocation.status_public same
  have stack : localStack a.state = localStack b.state := congrArg (· - 152#64) same.2.1
  cases left with
  | failure fail =>
    cases right with
    | failure => rw [ProfileInvocation.preflight_public same, stack]
    | success ok _ _ => exact (fail (status.trans ok)).elim
  | @success headA frontA ok path invA =>
    cases right with
    | failure fail => exact (fail (status.symm.trans ok)).elim
    | @success headB frontB ok' other invB =>
      have iterations : hkdfBlockCount a.length = hkdfBlockCount b.length := congrArg hkdfBlockCount same.1.length
      have front := path.same_trace (iterations.symm ▸ other) same ok
      have pcA : (loopState headA).rip = routineAddress base expand + 0x1cb#64 := by
        simpa only [lt_irrefl, if_false] using invA.guard_path (expand_room_of_status ok) (Nat.le_refl _)
      have pcB : (loopState headB).rip = routineAddress base expand + 0x1cb#64 := by
        simpa only [lt_irrefl, if_false] using invB.guard_path (expand_room_of_status ok') (Nat.le_refl _)
      have tail := exit_agree invA.live invB.live (invA.pc.trans invB.pc.symm)
        (invA.sp.trans (stack.trans invB.sp.symm)) (pcA.trans pcB.symm)
      rw [front, tail, stack]


theorem ProfileObserved.last_return {fast os base} {a : ProfileInvocation fast os base}
    {trace} (path : ProfileObserved a trace) :
    trace.getLast? = (frameReturnEvents .hkdfExpand (routineAddress base expand + 0x1d0#64)
      (localStack a.state)).getLast? := by
  cases path <;> simp only [List.getLast?_append, Option.some_or, frameReturnEvents, restoreEvents,
    returnSlots, List.getLast?_cons_cons, List.getLast?_singleton]

end Crypto.HKDFSHA256.X86_64
