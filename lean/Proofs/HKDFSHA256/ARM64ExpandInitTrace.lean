import Proofs.HKDFSHA256.ARM64ExpandPreflightTrace
import Proofs.HMACSHA256.ARM64KeyPublic

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress rangeEvents range_agree_on
  KeyWholeTrace key_whole_trace_equal)

set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

theorem ExpandInvocation.status_public {base : Addr} {a b : ExpandInvocation base} (same : a.Public b) :
    expandStatus a.buffers a.prk a.info a.length = expandStatus b.buffers b.prk b.info b.length := by
  have params := same.1
  simp only [expandStatus, hkdfExpand, hkdfExpandScratchRequired, params.length,
    params.scratchCapacity, params.outputCapacity, params.infoCount]
  by_cases large : hkdfMaxLength < b.length
  · simp only [if_pos large, HkdfExpandResult.status]
  · by_cases small : b.buffers.scratch.bytes < 129 + b.info.bytes.size ∨
        b.buffers.output.bytes < hkdfExpandOutputRequired b.length
    · simp only [if_neg large, if_pos small, HkdfExpandResult.status]
    · simp only [if_neg large, if_neg small, HkdfExpandResult.status]

theorem ExpandInvocation.success_seed_agree {base : Addr} {a b : ExpandInvocation base}
    (same : a.Public b) (success : expandStatus a.buffers a.prk a.info a.length = 0) :
    ∃ headA headB events,
      LinkedExecution base a.state events headA ∧ LinkedExecution base b.state events headB ∧
      LoopInvariant base a.buffers a.state headA a.prk a.info a.length 0 ∧
      LoopInvariant base b.buffers b.state headB b.prk b.info b.length 0 := by
  have ok := ExpandInvocation.status_public same |>.symm.trans success
  obtain ⟨pub, stack, link⟩ := same
  have stack' : localStack a.state = localStack b.state := congrArg (· - 192#64) stack
  have roomA := expand_room_of_success success
  have roomB := expand_room_of_success ok
  obtain ⟨checkedA, observedA, startA, _, preA, shapeA⟩ := a.caller.preflight
  obtain ⟨checkedB, observedB, startB, _, preB, shapeB⟩ := b.caller.preflight
  have starts : observedA = observedB := shapeA.trans ((ExpandInvocation.preflight_public ⟨pub, stack, link⟩).trans shapeB.symm)
  have atA := preA.destination
  have atB := preB.destination
  rw [success] at atA
  rw [ok] at atB
  have readyAt : checkedA.pc = checkedB.pc := atA.1.trans atB.1.symm
  have readyStack : checkedA.sp = checkedB.sp := preA.sp.trans (stack'.trans preB.sp.symm)
  obtain ⟨keyA, keyEventsA, keyRunA, _, keyedA, helperA, callShapeA, keyTraceA⟩ :=
    a.caller.normalize_key startA preA success
  obtain ⟨keyB, keyEventsB, keyRunB, _, keyedB, helperB, callShapeB, keyTraceB⟩ :=
    b.caller.normalize_key startB preB ok
  have keyArgs := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (expand_key_arguments base checkedA atA.1) (expand_key_arguments base checkedB atB.1)
    preA.live preB.live readyAt readyStack (by simp [RegistersAgree])).1
  have keyBody := key_whole_trace_equal keyTraceA keyTraceB
    ⟨rfl, readyStack, preA.params.prk.trans (pub.prkAddress.trans preB.params.prk.symm),
      congrArg (· + 96#64) readyStack, rfl, pub.prkOffset, pub.prkCount⟩
  have keys : keyEventsA = keyEventsB := by rw [callShapeA, callShapeB, keyArgs, keyBody]
  obtain ⟨copyA, copiesA, copyRunA, _, copiedA, copyShapeA, infoSetupA⟩ :=
    a.caller.copy_info roomA (startA.append keyRunA) keyedA
  obtain ⟨copyB, copiesB, copyRunB, _, copiedB, copyShapeB, infoSetupB⟩ :=
    b.caller.copy_info roomB (startB.append keyRunB) keyedB
  have infoAt : keyA.readReg64 .x20 = keyB.readReg64 .x20 :=
    keyedA.params.info.trans (pub.infoAddress.trans keyedB.params.info.symm)
  have infoSetup := (range_agree_on (before := [.x20]) (after := []) (by decide +kernel)
    infoSetupA infoSetupB keyedA.live keyedB.live (keyedA.pc.trans keyedB.pc.symm)
    (keyedA.sp.trans (stack'.trans keyedB.sp.symm))
    (by intro r found; obtain rfl := List.mem_singleton.mp found; exact infoAt)).1
  have copies : copiesA = copiesB := by
    rw [copyShapeA, copyShapeB, infoSetup, stack', pub.infoAddress, pub.scratchAddress, pub.infoOffset, pub.infoCount]
  let throughA := (startA.append keyRunA).append copyRunA
  let throughB := (startB.append keyRunB).append copyRunB
  obtain ⟨headA, seedA, seedRunA, _, invA, seedShapeA, writeA⟩ := a.caller.seed_loop roomA throughA copiedA
  obtain ⟨headB, seedB, seedRunB, _, invB, seedShapeB, writeB⟩ := b.caller.seed_loop roomB throughB copiedB
  have scratch : copyA.readReg64 .x21 = copyB.readReg64 .x21 :=
    copiedA.params.scratch.trans (pub.scratchAddress.trans copiedB.params.scratch.symm)
  have output : copyA.readReg64 .x22 = copyB.readReg64 .x22 :=
    copiedA.params.output.trans (pub.outputAddress.trans copiedB.params.output.symm)
  have readyPC : copyA.pc = copyB.pc := copiedA.pc.trans copiedB.pc.symm
  have readySP : copyA.sp = copyB.sp := copiedA.sp.trans (stack'.trans copiedB.sp.symm)
  have writeHeader := (range_agree_on (before := [.x21, .x22]) (after := []) (by decide +kernel)
    writeA writeB copiedA.live copiedB.live readyPC readySP (by
      intro r found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl
      · exact scratch
      · exact output)).1
  have registers := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (expand_seed_registers (seedHeader copyA)) (expand_seed_registers (seedHeader copyB))
    copiedA.live copiedB.live (congrArg (· + 24#64) readyPC) readySP (by simp [RegistersAgree])).1
  have seeds : seedA = seedB := by rw [seedShapeA, seedShapeB, writeHeader, registers]
  have both : ((observedA ++ keyEventsA) ++ copiesA) ++ seedA =
      ((observedB ++ keyEventsB) ++ copiesB) ++ seedB := by rw [starts, keys, copies, seeds]
  exact ⟨headA, headB, _, throughA.append seedRunA, both.symm ▸ throughB.append seedRunB, invA, invB⟩

end Crypto.HKDFSHA256.ARM64
