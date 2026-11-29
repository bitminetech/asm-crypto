import Proofs.HKDFSHA256.X86ExpandExecution
import Proofs.HKDFSHA256.X86ExpandTraceFragments

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference
open Crypto.HMACSHA256.X86_64 (routineAddress rangeEvents finish_native_events_equal FinishPublic)

set_option maxRecDepth 8192
set_option maxHeartbeats 5800000

theorem InnerTrace.same_trace {base a b s t headA headB prkA prkB infoA infoB n m i xs ys}
    (left : InnerTrace base a s headA infoA i xs) (right : InnerTrace base b t headB infoB i ys)
    (invA : LoopInvariant base a s headA prkA infoA n i)
    (invB : LoopInvariant base b t headB prkB infoB m i)
    (same : ExpandPublic a b prkA infoA prkB infoB n m) (stack : localStack s = localStack t) : xs = ys := by
  have pc := invA.pc.trans invB.pc.symm
  have sp := invA.sp.trans (stack.trans invB.sp.symm)
  have scratch := invA.scratch.trans (same.scratchAddress.trans invB.scratch.symm)
  have length := invA.lengthValue.trans ((congrArg (BitVec.ofNat 64) same.length).trans invB.lengthValue.symm)
  have produced : headA.mem.readSize .q (headA.regs.get .rsp + 96#64) =
      headB.mem.readSize .q (headB.regs.get .rsp + 96#64) := by
    rw [invA.sp, invB.sp]
    exact invA.produced.trans invB.produced.symm
  have count := invA.infoLength.trans ((congrArg (BitVec.ofNat 64) same.infoCount).trans invB.infoLength.symm)
  have ctr := invA.counter.trans invB.counter.symm
  have branch : (loopState headA).rip = (loopState headB).rip := by
    unfold loopState
    rw [pc, length, produced]
  have tagPC : (tagState (loopState headA)).rip = (tagState (loopState headB)).rip := by
    change (loopState headA).rip + (if headA.regs.get .r15 = 1#64 then 18#64 else 43#64) =
      (loopState headB).rip + (if headB.regs.get .r15 = 1#64 then 18#64 else 43#64)
    rw [branch, ctr]
  have tagAddress : tagPointer (loopState headA) = tagPointer (loopState headB) := by
    change headA.regs.get .r12 + 128#64 + headA.regs.get .rbx = headB.regs.get .r12 + 128#64 + headB.regs.get .rbx
    rw [scratch, count]
  let stageA := tagState (loopState headA)
  let stageB := tagState (loopState headB)
  have work : stageA.regs.get .r12 = stageB.regs.get .r12 := by
    simpa (config := {decide := true}) only [stageA, stageB, tagState, loopState, Regs.get_set_ne] using scratch
  have loopStart : rangeEvents loopCode headA = rangeEvents loopCode headB := by
    rw [loop_events headA invA.live, loop_events headB invB.live, pc, sp]
  have tagged : rangeEvents tagCode (loopState headA) = rangeEvents tagCode (loopState headB) := by
    rw [tag_events (loopState headA) invA.live, tag_events (loopState headB) invB.live, branch, tagAddress]
  have headers : rangeEvents (headerCode (decide (i = 0))) stageA =
      rangeEvents (headerCode (decide (i = 0))) stageB := by
    rw [header_events stageA _ invA.live, header_events stageB _ invB.live, show stageA.rip = stageB.rip from tagPC, work]
  have headPC (first : Bool) :
      (headerState stageA first).rip = (headerState stageB first).rip := congrArg (· + 18#64) tagPC
  have opening : rangeEvents firstPadCode (headerState stageA true) =
      rangeEvents firstPadCode (headerState stageB true) := by
    rw [first_pad_events (headerState stageA true) invA.live, first_pad_events (headerState stageB true) invB.live, headPC true]
  have previous : rangeEvents previousCode (headerState stageA false) =
      rangeEvents previousCode (headerState stageB false) := by
    have prevSP : (headerState stageA false).regs.get .rsp = (headerState stageB false).regs.get .rsp := by
      simpa (config := {decide := true}) only [stageA, stageB, headerState, tagState, loopState, Regs.get_set_ne] using sp
    have prevScratch : (headerState stageA false).regs.get .r12 = (headerState stageB false).regs.get .r12 := by
      simpa (config := {decide := true}) only [headerState, Regs.get_set_ne] using work
    rw [previous_events (headerState stageA false) invA.live, previous_events (headerState stageB false) invB.live, headPC false, prevSP, prevScratch]
  have pad : (iterationPad a i).base = (iterationPad b i).base :=
    congrArg (· + BitVec.ofNat 64 (iterationPadOffset i)) same.scratchAddress
  change rangeEvents (headerCode (decide (i = 0))) (tagState (loopState headA)) =
    rangeEvents (headerCode (decide (i = 0))) (tagState (loopState headB)) at headers
  rw [left.shape, right.shape, loopStart, tagged, headers, stack, pad]
  by_cases initial : i = 0
  · rw [if_pos initial, if_pos initial]
    rw [show rangeEvents firstPadCode (headerState (tagState (loopState headA)) true) = _ from opening]
  · rw [if_neg initial, if_neg initial]
    rw [show rangeEvents previousCode (headerState (tagState (loopState headA)) false) = _ from previous]

theorem OutputTrace.same_trace {base a b s t readyA readyB n m i xs ys}
    (left : OutputTrace base a s readyA n i xs) (right : OutputTrace base b t readyB m i ys)
    (length : n = m) (output : a.output.base = b.output.base) (stack : localStack s = localStack t)
    (pc : readyA.rip = readyB.rip) (sp : readyA.regs.get .rsp = readyB.regs.get .rsp)
    (la : readyA.ms = none) (lb : readyB.ms = none) : xs = ys := by
  have dest : (blockOutputSlice a n i).base = (blockOutputSlice b m i).base :=
    congrArg (· + BitVec.ofNat 64 (24 + 32 * i)) output
  have amount : min (n - 32 * i) 32 = min (m - 32 * i) 32 := congrArg (fun k => min (k - 32 * i) 32) length
  have counter := loop_step_events left.copyLive right.copyLive (left.copyPC.trans right.copyPC.symm)
    (left.copySP.trans (stack.trans right.copySP.symm))
  rw [left.shape, right.shape, output_events la lb pc sp, stack, amount, dest, counter]

theorem BlockTrace.same_trace {base a b s t headA headB prkA prkB infoA infoB n m i xs ys}
    (left : BlockTrace base a s headA prkA infoA n i xs)
    (right : BlockTrace base b t headB prkB infoB m i ys)
    (invA : LoopInvariant base a s headA prkA infoA n i)
    (invB : LoopInvariant base b t headB prkB infoB m i)
    (same : ExpandPublic a b prkA infoA prkB infoB n m) (stack : localStack s = localStack t) : xs = ys := by
  have input := left.inputTrace.same_trace right.inputTrace invA invB same stack
  have argsA := finish_arguments (base := base)
    ((left.formatted.kept .r12 (by decide) (by decide) (by decide)).trans invA.scratch)
    left.formatted.sp left.formatted.live left.formatted.df
  have argsB := finish_arguments (base := base)
    ((right.formatted.kept .r12 (by decide) (by decide) (by decide)).trans invB.scratch)
    right.formatted.sp right.formatted.live right.formatted.df
  have arguments : FinishPublic (expandFinishState base left.message) (expandFinishState base right.message)
      (hkdfBlockInner prkA infoA i a.scratch.bytes) (hkdfBlockInner prkB infoB i b.scratch.bytes) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [argsA.sp, argsB.sp, stack]
    · rw [argsA.input, argsB.input, same.scratchAddress]
    · rw [argsA.key, argsB.key, stack]
    · rw [argsA.output, argsB.output, stack]
    · rfl
    · rw [hkdfBlockInner_size, hkdfBlockInner_size, same.infoCount]
  have calls : rangeEvents finishCallCode left.message = rangeEvents finishCallCode right.message := by
    rw [finish_call_events _ left.formatted.live, finish_call_events _ right.formatted.live,
      left.formatted.pc, right.formatted.pc, left.formatted.sp, right.formatted.sp, stack]
  have output := left.outputTrace.same_trace right.outputTrace same.length same.outputAddress stack
    (left.finished.pc.trans right.finished.pc.symm) (left.finished.sp.trans (stack.trans right.finished.sp.symm))
    left.finished.live right.finished.live
  rw [left.shape, right.shape, input, output, left.finishShape, right.finishShape, calls, finish_native_events_equal arguments]

end Crypto.HKDFSHA256.X86_64
