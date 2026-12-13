import Proofs.HKDFSHA256.RISCV64ExpandConcurrency
import Proofs.HKDFSHA256.RISCV64ExpandBlockTrace

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.RISCV64 (ProgramExecution ScheduledExecution CostedScheduledExecution scheduled_equal_timing
  routineAddress runOpsEvents key_same_trace copyPayloadEvents setPC_reg instructionUnits)

set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

theorem ExpandInvocation.status_public {base : Addr} {a b : ExpandInvocation base} (same : a.Public b) :
    expandStatus a.buffers a.prk a.info a.length = expandStatus b.buffers b.prk b.info b.length := by
  have p := same.1
  simp only [expandStatus, hkdfExpand, hkdfExpandScratchRequired, p.length, p.scratchCapacity, p.outputCapacity, p.infoCount]
  by_cases long : hkdfMaxLength < b.length
  · simp only [if_pos long, HkdfExpandResult.status]
  · by_cases small : b.buffers.scratch.bytes < 129 + b.info.bytes.size ∨
        b.buffers.output.bytes < hkdfExpandOutputRequired b.length
    · simp only [if_neg long, if_pos small, HkdfExpandResult.status]
    · simp only [if_neg long, if_neg small, HkdfExpandResult.status]

theorem ExpandInvocation.preflight_public {base : Addr} {a b : ExpandInvocation base} (same : a.Public b) :
    preflightEvents base a.buffers a.state a.info a.length = preflightEvents base b.buffers b.state b.info b.length := by
  have p := same.1
  simp only [preflightEvents, p.length, p.scratchCapacity, p.outputCapacity, p.lengthAddress, p.infoAddress,
    p.scratchAddress, p.outputAddress, p.infoCount, hkdfExpandScratchRequired, same.2.1]
  rfl

private theorem key_public {base : Addr} {one two : CPU} {a b : ExpandBuffers} {n m : Nat}
    (left : Parameters a one n) (right : Parameters b two m) (source : a.prk.base = b.prk.base)
    (sp : one.reg 2#5 = two.reg 2#5) :
    (expandKeyState base one).reg 10#5 = (expandKeyState base two).reg 10#5 ∧
      (expandKeyState base one).reg 11#5 = (expandKeyState base two).reg 11#5 ∧
      (expandKeyState base one).reg 2#5 = (expandKeyState base two).reg 2#5 := by
  have input := left.prk.trans (source.trans right.prk.symm)
  have stack : one.reg 2 = two.reg 2 := sp
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [expandKeyState, setPC_reg, reg_put, if_true, if_false, input, sp, stack]

theorem ExpandInvocation.success_seed_agree {base : Addr} {a b : ExpandInvocation base} (same : a.Public b)
    (success : expandStatus a.buffers a.prk a.info a.length = 0) :
    ∃ headA headB events, ProgramExecution base a.state events headA ∧ ProgramExecution base b.state events headB ∧
      LoopInvariant base a.buffers a.state headA a.prk a.info a.length 0 ∧
      LoopInvariant base b.buffers b.state headB b.prk b.info b.length 0 ∧
      events.length ≤ 63 + Crypto.HMACSHA256.RISCV64.keyStepBound a.prk.bytes.size +
        8 * (a.info.bytes.size / 8) + 7 * (a.info.bytes.size % 8) := by
  have p := same.1
  have ok := (ExpandInvocation.status_public same).symm.trans success
  have roomA := expand_room_of_status success
  have roomB := expand_room_of_status ok
  have stack : localStack a.state = localStack b.state := congrArg (· - 208#64) same.2.1
  obtain ⟨checkA, firstA, frontA, checkBound, preA, shapeA⟩ := a.caller.preflight_with_events
  obtain ⟨checkB, firstB, frontB, _, preB, shapeB⟩ := b.caller.preflight_with_events
  have start := shapeA.trans ((ExpandInvocation.preflight_public same).trans shapeB.symm)
  have pathA := preA.next
  have pathB := preB.next
  rw [success] at pathA
  rw [ok] at pathB
  have checkSP := preA.sp.trans (stack.trans preB.sp.symm)
  obtain ⟨input, output, sp⟩ := key_public pathA.2.1 pathB.2.1 p.prkAddress checkSP
  obtain ⟨keyA, keyEventsA, x, keyRunA, keyBound, keyShapeA, keyTraceA, keyResultA⟩ := a.caller.normalize_key frontA preA success
  obtain ⟨keyB, keyEventsB, y, keyRunB, _, keyShapeB, keyTraceB, keyResultB⟩ := b.caller.normalize_key frontB preB ok
  have helper := key_same_trace keyTraceA keyTraceB rfl sp input output p.prkOffset p.prkCount
  have keys : keyEventsA = keyEventsB := by
    rw [keyShapeA, keyShapeB, key_args_agree (pathA.1.trans pathB.1.symm), helper]
  let throughKeyA := frontA.append keyRunA
  let throughKeyB := frontB.append keyRunB
  obtain ⟨copyA, copyEventsA, copyRunA, copyShapeA, copyBound, copyResultA⟩ :=
    a.caller.copy_info roomA.scratch throughKeyA keyResultA
  obtain ⟨copyB, copyEventsB, copyRunB, copyShapeB, _, copyResultB⟩ :=
    b.caller.copy_info roomB.scratch throughKeyB keyResultB
  have infoPtr := keyResultA.infoPtr.trans (p.infoAddress.trans keyResultB.infoPtr.symm)
  have copies : copyEventsA = copyEventsB := by
    rw [copyShapeA, copyShapeB, info_args_agree (keyResultA.pc.trans keyResultB.pc.symm) infoPtr,
      p.infoAddress, p.scratchAddress, p.infoOffset, p.infoCount]
  let throughCopyA := throughKeyA.append copyRunA
  let throughCopyB := throughKeyB.append copyRunB
  obtain ⟨headA, seedA, initA, seedBound, readyA, seedShapeA⟩ := a.caller.seed_loop roomA throughCopyA copyResultA
  obtain ⟨headB, seedB, initB, _, readyB, seedShapeB⟩ := b.caller.seed_loop roomB throughCopyB copyResultB
  have seeds := seed_agree (copyResultA.pc.trans copyResultB.pc.symm)
    (copyResultA.scratch.trans (p.scratchAddress.trans copyResultB.scratch.symm))
    (copyResultA.output.trans (p.outputAddress.trans copyResultB.output.symm))
  have all : ((firstA ++ keyEventsA) ++ copyEventsA) ++ seedA =
      ((firstB ++ keyEventsB) ++ copyEventsB) ++ seedB := by rw [start, keys, copies, seedShapeA, seedShapeB, seeds]
  refine ⟨headA, headB, _, throughCopyA.append initA, all.symm ▸ throughCopyB.append initB, readyA, readyB, ?_⟩
  change (((firstA ++ keyEventsA) ++ copyEventsA) ++ seedA).length ≤ _
  simp only [List.length_append]
  omega

private theorem exit_agree {a b : CPU} (pc : a.pc = b.pc) (zeroPC : (loopState a).pc = (loopState b).pc) :
    runOpsEvents loopCode a ++ runOpsEvents successCode (loopState a) =
      runOpsEvents loopCode b ++ runOpsEvents successCode (loopState b) := by
  rw [loop_agree pc]
  change _ ++ [[Access.fetch (loopState a).pc 2]] = _ ++ [[Access.fetch (loopState b).pc 2]]
  rw [zeroPC]

theorem ExpandInvocation.executions_agree_with_return {base : Addr} {a b : ExpandInvocation base} (same : a.Public b) :
    ∃ outA outB events, ProgramExecution base a.state events outA ∧ ProgramExecution base b.state events outB ∧
      ExpandResult a.buffers a.state outA a.prk a.info a.length (fun _ => True) ∧
      ExpandResult b.buffers b.state outB b.prk b.info b.length (fun _ => True) ∧
      events.getLast? = some [.fetch (routineAddress base expand + 0x1e8#64) 2] ∧
      events.length ≤ expandStepBound a.prk.bytes.size a.info.bytes.size := by
  let limit := hkdfBlockCount a.length
  let limitB := hkdfBlockCount b.length
  have p := same.1
  have stack : localStack a.state = localStack b.state := congrArg (· - 208#64) same.2.1
  have status := ExpandInvocation.status_public same
  by_cases success : expandStatus a.buffers a.prk a.info a.length = 0
  · have ok := status.symm.trans success
    have roomA := expand_room_of_status success
    have roomB := expand_room_of_status ok
    have limits : limit = limitB := congrArg hkdfBlockCount p.length
    obtain ⟨startA, startB, front, runA, runB, initA, initB, startBound⟩ := ExpandInvocation.success_seed_agree same success
    let blockBound := expandBlockBound a.info.bytes.size
    have loops (fuel index : Nat) (done : index + fuel = limit) (headA headB : CPU) (events : List (List Access))
        (left : ProgramExecution base a.state events headA) (right : ProgramExecution base b.state events headB)
        (invA : LoopInvariant base a.buffers a.state headA a.prk a.info a.length index)
        (invB : LoopInvariant base b.buffers b.state headB b.prk b.info b.length index)
        (budget : events.length ≤ front.length + index * blockBound) :
        ∃ stopA stopB trace, ProgramExecution base a.state trace stopA ∧ ProgramExecution base b.state trace stopB ∧
          LoopInvariant base a.buffers a.state stopA a.prk a.info a.length limit ∧
          LoopInvariant base b.buffers b.state stopB b.prk b.info b.length limitB ∧
          trace.length ≤ front.length + limit * blockBound := by
      induction fuel generalizing index headA headB events with
      | zero =>
        have last : index = limit := by omega
        exact ⟨headA, headB, events, left, right, last ▸ invA, (last.trans limits) ▸ invB, last ▸ budget⟩
      | succ fuel ih =>
        have anotherA : index < limit := by omega
        have anotherB : index < limitB := limits ▸ anotherA
        obtain ⟨nextA, xs, stepA, size, nextInvA, ⟨tA⟩⟩ := a.caller.expand_block roomA left invA anotherA
        obtain ⟨nextB, ys, stepB, _, nextInvB, ⟨tB⟩⟩ := b.caller.expand_block roomB right invB anotherB
        have steps := tA.same_trace tB invA invB p stack
        exact ih (index + 1) (by omega) nextA nextB (events ++ xs)
          (left.append stepA) (right.append (steps.symm ▸ stepB)) nextInvA nextInvB (by
            change xs.length ≤ blockBound at size
            simp only [List.length_append, Nat.succ_mul]
            omega)
    obtain ⟨stopA, stopB, trace, bodyA, bodyB, invA, invB, loopBound⟩ :=
      loops limit 0 (Nat.zero_add _) startA startB front runA runB initA initB (by simp)
    obtain ⟨outA, tailA, backA, endBound, resultA, shapeA⟩ := a.caller.leave_loop roomA bodyA invA success
    obtain ⟨outB, tailB, backB, _, resultB, shapeB⟩ := b.caller.leave_loop roomB bodyB invB ok
    have pcA : (loopState stopA).pc = routineAddress base expand + 0x1ca#64 := by
      simpa only [limit, lt_irrefl, if_false] using invA.guard_path roomA (Nat.le_refl limit)
    have pcB : (loopState stopB).pc = routineAddress base expand + 0x1ca#64 := by
      simpa only [limitB, lt_irrefl, if_false] using invB.guard_path roomB (Nat.le_refl limitB)
    have exits := exit_agree (invA.pc.trans invB.pc.symm) (pcA.trans pcB.symm)
    have tails : tailA = tailB := by rw [shapeA, shapeB, exits, stack]
    refine ⟨outA, outB, trace ++ tailA, bodyA.append backA, bodyB.append (tails.symm ▸ backB), resultA, resultB, ?_, ?_⟩
    · simp only [shapeA, List.getLast?_append, expandReturnLast, Option.some_or]
    · have blocks := hkdfBlockCount_bound a.length roomA.lengthBound
      have limitBound : limit * blockBound ≤ 255 * blockBound := Nat.mul_le_mul_right blockBound blocks
      change (trace ++ tailA).length ≤ expandStepBound a.prk.bytes.size a.info.bytes.size
      simp only [List.length_append, expandStepBound]
      dsimp only [blockBound] at loopBound limitBound
      omega
  · have no : expandStatus b.buffers b.prk b.info b.length ≠ 0 := fun h => success (status.trans h)
    obtain ⟨outA, xs, runA, failBound, resultA, shapeA⟩ := a.caller.failure_with_events success
    obtain ⟨outB, ys, runB, _, resultB, shapeB⟩ := b.caller.failure_with_events no
    have tail : xs = ys := by rw [shapeA, shapeB, ExpandInvocation.preflight_public same, stack]
    refine ⟨outA, outB, xs, runA, tail.symm ▸ runB, resultA, resultB, ?_, ?_⟩
    · simp only [shapeA, List.getLast?_append, expandReturnLast, Option.some_or]
    · unfold expandStepBound
      omega

theorem expand_timing_owned {base : Addr} (a b : ExpandInvocation base)
    (envA : expandSpecification.Environment a) (envB : expandSpecification.Environment b)
    (same : a.Public b) (profile : expandSpecification.Profile base) :
    ∃ (outA outB : CPU) (events : List (List Access)) (cost : Nat),
      expandSpecification.costed a envA profile events outA cost ∧
      expandSpecification.costed b envB profile events outB cost ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess a.scope (memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess b.scope (memoryEvent access)) := by
  obtain ⟨aOut, bOut, events, runA, runB, aResult, bResult, _, _⟩ := ExpandInvocation.executions_agree_with_return same
  obtain ⟨outA, scheduledA, resultA, ownedA⟩ := a.scheduled_result envA runA aResult
  obtain ⟨outB, scheduledB, resultB, ownedB⟩ := b.scheduled_result envB runB bResult
  obtain ⟨cost, left, right⟩ := scheduled_equal_timing scheduledA scheduledB
    (resultA.pc.trans (same.2.2.trans resultB.pc.symm)) profile
  exact ⟨outA, outB, events, cost, left, right, ownedA, ownedB⟩

theorem expand_timing : expandSpecification.Timing := by
  intro base a b envA envB same profile
  obtain ⟨outA, outB, events, cost, left, right, _, _⟩ := expand_timing_owned a b envA envB same profile
  exact ⟨outA, outB, events, cost, left, right⟩

namespace hkdf_expand

def symbolicRequirements : Stateless.Requirements := expandSpecification.requirements

theorem legacyEqual : Stateless.Equal symbolicRequirements := by
  exact expandSpecification.equal expand_complete expand_timing instructionUnits
    (fun {_} _ _ _ _ _ _ run => CostedScheduledExecution.erase run)

end hkdf_expand
end Crypto.HKDFSHA256.RISCV64
