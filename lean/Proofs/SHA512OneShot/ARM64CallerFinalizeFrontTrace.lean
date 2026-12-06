import Proofs.SHA512OneShot.ARM64CallerTailTrace
import Proofs.SHA512OneShot.ARM64CallerFinalSite
import Proofs.Ed25519PublicKey.ARM64SHA512WrapperControlTrace

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enter_code)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.ARM64
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay wrapperArgs_linkedTracePublic_count wrapperCall_linkedTracePublic_count)

private theorem updateLink {base : Word} (call : Invocation base) :
    (wrapperUpdateEntry call.view).readReg64 .lr = base + 60#64 := by
  have shape (s : Arm64.State) : (wrapperCallee .update s).readReg64 .lr = (wrapperCallee .update s).pc - 100#64 := by
    change s.pc + 4#64 = s.pc + 104#64 - 100#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stroke : (wrapperUpdateEntry call.view).readReg64 .lr = (wrapperUpdateEntry call.view).pc - 100#64 :=
    shape (wrapperUpdateSite call.view)
  rw [stroke, (callerUpdateStage call).pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem updateProgram_loaded {base : Word} (call : Invocation base) :
    (SeedRoutine.update.image (base + 160#64)).CodeLoaded call.view.mem := by
  apply call.codeSlice _ 160 rfl _ call.caller.image.update
  change 160 + (SeedRoutine.update.image 0#64).code.length ≤ 2256
  decide +kernel

theorem finalizeProgram_loaded {base : Word} (call : Invocation base) :
    (seedFinalProgram (base + 384#64)).CodeLoaded call.view.mem := by
  apply call.codeSlice _ 384 rfl _ call.caller.image.final
  change 384 + (seedFinalProgram 0#64).code.length ≤ 2256
  decide +kernel

theorem wrapperProgram_loaded {base : Word} (call : Invocation base) :
    (seedWrapperProgram base).CodeLoaded call.view.mem := by
  apply call.codeSlice _ 0 (by change base = base + 0#64; rw [BitVec.add_zero]) _ call.caller.image.wrapper
  change (seedWrapperProgram 0#64).code.length ≤ 2256
  decide +kernel

set_option maxRecDepth 8192 in
theorem callerUpdate_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (input : a.view.readReg64 .x0 = b.view.readReg64 .x0)
    (offset : a.message.offset = b.message.offset) (size : a.message.bytes.size = b.message.bytes.size) :
    ∃ es, LinkedReplay a.view es (callerUpdated a.view a.message) ∧
      LinkedReplay b.view es (callerUpdated b.view b.message) ∧
      es.length ≤ 16000 * (messageBlocks a.message.bytes.data).length + 1100 := by
  obtain ⟨_, frontA, frontB, frontBound⟩ := callerBlockFront_trace a b sp input
  have textA := updateProgram_loaded a
  have textB := updateProgram_loaded b
  obtain ⟨_, bodyA, bodyB, bodyBound⟩ := callerTail_trace a b sp input offset size
    (frontA.keepsCode textA) (frontB.keepsCode textB)
  have preA := frontA.append bodyA
  have preB := frontB.append bodyB
  have pc (call : Invocation base) :
      (callerUpdateBody call.view call.message).pc =
        base + 160#64 + BitVec.ofNat 64 (SeedRoutine.update.restoreOffset - 4) := by
    have done := updateBody_result call.blockFront _ (callerUpdateData call)
    rw [show (callerUpdateBody call.view call.message).pc = _ from done.pc,
      show call.blockFront.pc = _ from (callerBlockSite call).cursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have sp' := (callerUpdateStage a).stack.trans
    ((congrArg (fun p : Word => p - 304#64) sp).trans (callerUpdateStage b).stack.symm)
  obtain ⟨_, tailA, tailB, tailBound⟩ := statusRestore_trace .update (callerUpdateReturnFrame a)
    (callerUpdateReturnFrame b) (pc a) (pc b) (preA.keepsCode textA) (preB.keepsCode textB)
    (linkedRunning preA) (linkedRunning preB) sp' ((updateLink a).trans (updateLink b).symm)
  refine ⟨_, preA.append tailA, preB.append tailB, ?_⟩
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
private theorem wrapperFinalCall_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp)
    (textA : (seedWrapperProgram base).CodeLoaded (callerUpdated a.view a.message).mem)
    (textB : (seedWrapperProgram base).CodeLoaded (callerUpdated b.view b.message).mem) :
    ∃ es, LinkedReplay (callerUpdated a.view a.message) es (callerFinalizeEntry a.view a.message) ∧
      LinkedReplay (callerUpdated b.view b.message) es (callerFinalizeEntry b.view b.message) ∧ es.length ≤ 8 := by
  let s := callerUpdated a.view a.message
  let t := callerUpdated b.view b.message
  have ra := callerUpdateReturn a
  have rb := callerUpdateReturn b
  have pcS : s.pc = base + 60#64 := ra.returns.trans (updateLink a)
  have pcT : t.pc = base + 60#64 := rb.returns.trans (updateLink b)
  have stateA := (nextArguments_control s).2
  have stateB := (nextArguments_control t).2
  have sp' : s.sp = t.sp := ra.stack.trans ((callerUpdateStage a).stack.trans
    ((congrArg (fun p : Word => p - 304#64) sp).trans ((callerUpdateStage b).stack.symm.trans rb.stack.symm)))
  have aliveS := ra.status.trans (callerUpdateStage a).running
  have aliveT := rb.status.trans (callerUpdateStage b).running
  obtain ⟨_, setupS, setupT, argsSP, _, argsCount⟩ := wrapperArgs_linkedTracePublic_count wrapperArgs_decodes.2.2.1
    (by decide +kernel) (by decide +kernel) pcS pcT textA textB
    (stateA.2.trans aliveS) (stateB.2.trans aliveT) sp'
  have siteS : (callerFinalSite a.view a.message).pc = base + 68#64 := by
    rw [show (callerFinalSite a.view a.message).pc = _ from stateA.1, pcS, BitVec.add_assoc]
    rfl
  have siteT : (callerFinalSite b.view b.message).pc = base + 68#64 := by
    rw [show (callerFinalSite b.view b.message).pc = _ from stateB.1, pcT, BitVec.add_assoc]
    rfl
  obtain ⟨_, callS, callT, count⟩ := wrapperCall_linkedTracePublic_count .finalize siteS siteT
    (setupS.keepsCode textA) (setupT.keepsCode textB) (stateA.2.trans aliveS) (stateB.2.trans aliveT) argsSP
  exact ⟨_, setupS.append callS, setupT.append callT, by
    rw [List.length_append, argsCount, count]
    decide +kernel⟩

set_option maxRecDepth 8192 in
theorem finalizeSetup_trace {base : Word} {s t : Arm64.State}
    (a : SeedFrameGrants s) (b : SeedFrameGrants t)
    (p : s.pc = base) (q : t.pc = base) (sp : s.sp = t.sp)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem) :
    ∃ es, LinkedReplay s es (finalStarted s) ∧ LinkedReplay t es (finalStarted t) ∧ es.length ≤ 32 := by
  let u := finalSaved s
  let v := finalSaved t
  have frameS := seedFrame_enter .finalize s a
  have frameT := seedFrame_enter .finalize t b
  have first := (seedFrames_decodes .finalize).1
  obtain ⟨_, saveS⟩ := fragment_replay first (by simpa using p) textS (frameS.status.trans liveS)
  obtain ⟨_, saveT⟩ := fragment_replay first (by simpa using q) textT (frameT.status.trans liveT)
  have same := saveS.decoded_events.trans
    ((seedFrame_savePublic .finalize a b (p.trans q.symm) sp).trans saveT.decoded_events.symm)
  have argumentPC (state : Arm64.State) (frame : SeedFrameGrants state) (pos : state.pc = base) :
      (finalSaved state).pc = base + 28#64 :=
    (congrArg Arm64.State.pc (enter_code state 96#64 frame.aligned frame.bottom frame.write)).trans
      (congrArg (fun p : Word => p + 28#64) pos)
  have pcS := argumentPC s a p
  have pcT := argumentPC t b q
  have f := checkStraightLine_permitted first
  have args : checkStraightLine seedFinalProgram 28 finalArgs = true := by decide +kernel
  obtain ⟨_, argS⟩ := fragment_replay args pcS (saveS.keeps_code f textS)
    ((finalArgs_effect u).status.trans (frameS.status.trans liveS))
  obtain ⟨_, argT⟩ := fragment_replay args pcT (saveT.keeps_code f textT)
    ((finalArgs_effect v).status.trans (frameT.status.trans liveT))
  have savedSP := frameS.stack.trans
    ((congrArg (fun p : Word => p - 96#64 - SeedRoutine.finalize.locals) sp).trans frameT.stack.symm)
  have fields : PublicRegisters [] u v := ⟨pcS.trans pcT.symm, savedSP, by simp⟩
  have agree := (replay_public argS argT fields (by intro impossible; contradiction) (by decide +kernel)).1
  have g := localLinkedForms (checkStraightLine_permitted args)
  have localForm := localLinkedForms f
  exact ⟨_, (LinkedReplay.from saveS localForm).append (LinkedReplay.from argS g),
    (same.symm ▸ LinkedReplay.from saveT localForm).append (agree.symm ▸ LinkedReplay.from argT g), by
    rw [List.length_append, saveS.event_count, argS.event_count]
    decide +kernel⟩

set_option maxRecDepth 8192 in
theorem callerFinalizeFront_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (input : a.view.readReg64 .x0 = b.view.readReg64 .x0)
    (offset : a.message.offset = b.message.offset) (size : a.message.bytes.size = b.message.bytes.size) :
    ∃ es, LinkedReplay a.view es (callerFinalizeStarted a.view a.message) ∧
      LinkedReplay b.view es (callerFinalizeStarted b.view b.message) ∧
      es.length ≤ 16000 * (messageBlocks a.message.bytes.data).length + 1150 := by
  obtain ⟨_, updateA, updateB, updateBound⟩ := callerUpdate_trace a b sp input offset size
  obtain ⟨_, callA, callB, callBound⟩ := wrapperFinalCall_trace a b sp
    (updateA.keepsCode (wrapperProgram_loaded a)) (updateB.keepsCode (wrapperProgram_loaded b))
  have pa := updateA.append callA
  have pb := updateB.append callB
  have sa := callerFinalizeSite a
  have sb := callerFinalizeSite b
  have same := sa.entryStack.trans ((congrArg (fun p : Word => p - 304#64) sp).trans sb.entryStack.symm)
  obtain ⟨_, finishA, finishB, finishBound⟩ := finalizeSetup_trace sa.frame sb.frame sa.entryPC sb.entryPC same
    sa.entryLive sb.entryLive (pa.keepsCode (finalizeProgram_loaded a)) (pb.keepsCode (finalizeProgram_loaded b))
  exact ⟨_, pa.append finishA, pb.append finishB, by simp only [List.length_append]; omega⟩

end Crypto.SHA512OneShot.ARM64
