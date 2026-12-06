import Proofs.SHA512OneShot.ARM64CallerUpdateFront
import Proofs.Ed25519PublicKey.ARM64SHA512WrapperControlTrace

namespace Crypto.SHA512OneShot.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction wrapperSave_linkedTracePublic_count
  wrapperArgs_linkedTracePublic_count wrapperCall_linkedTracePublic_count)

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem wrapperInitSame {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (a : s.readReg64 .x0 = s.sp) (b : t.readReg64 .x0 = t.sp)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters [0#5, 30#5] s t := by
  refine ⟨pc, sp, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact a.trans (sp.trans b.symm)
  · exact lr

private theorem wrapperInit_argsTrace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 32#64) (pcT : t.pc = base + 32#64)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (aliveS : (runDecoded wrapperInitArgs s).status = .Running)
    (aliveT : (runDecoded wrapperInitArgs t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded wrapperInitArgs s) ∧ LinkedReplay t es (runDecoded wrapperInitArgs t) ∧
      (runDecoded wrapperInitArgs s).sp = (runDecoded wrapperInitArgs t).sp ∧
      (runDecoded wrapperInitArgs s).pc = (runDecoded wrapperInitArgs t).pc ∧ es.length = wrapperInitArgs.length :=
  wrapperArgs_linkedTracePublic_count wrapperArgs_decodes.1 (by decide +kernel) (by decide +kernel)
    pcS pcT textS textT aliveS aliveT sp

private theorem wrapper_traceThroughInit_count {base : Word} {s t : Arm64.State}
    (a : CallerInitStages base s) (b : CallerInitStages base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (wrapperInitialized s) ∧ LinkedReplay t es (wrapperInitialized t) ∧
      (wrapperInitialized s).pc = base + 48#64 ∧ (wrapperInitialized t).pc = base + 48#64 ∧
      (wrapperInitialized s).sp = (wrapperInitialized t).sp ∧ es.length ≤ 128 := by
  obtain ⟨_, saveS, saveT, saveCount⟩ := wrapperSave_linkedTracePublic_count a.frame b.frame pcS pcT textS textT liveS liveT sp
  let u := wrapperSaved s
  let v := wrapperSaved t
  have frameS := seedFrame_enter .wrapper s a.frame
  have frameT := seedFrame_enter .wrapper t b.frame
  have savedSP : u.sp = v.sp := frameS.stack.trans ((congrArg (fun p => p - 96#64 - SeedRoutine.wrapper.locals)
    sp).trans frameT.stack.symm)
  have beforeS := (wrapperSaved_pc s a.frame).trans (congrArg (· + 32#64) pcS)
  have beforeT := (wrapperSaved_pc t b.frame).trans (congrArg (· + 32#64) pcT)
  have enteredS := wrapperStart_replays base s a.frame pcS textS liveS
  have enteredT := wrapperStart_replays base t b.frame pcT textT liveT
  have savedTextS := saveS.keepsCode textS
  have savedTextT := saveT.keepsCode textT
  obtain ⟨_, argsS, argsT, argsSP, _, argsCount⟩ := wrapperInit_argsTrace beforeS beforeT savedTextS savedTextT
    enteredS.2.2 enteredT.2.2 savedSP
  have callTextS := argsS.keepsCode savedTextS
  have callTextT := argsT.keepsCode savedTextT
  have viewS := (wrapperCall_replays .init base (wrapperInitSite s) enteredS.2.1 callTextS enteredS.2.2).2
  have viewT := (wrapperCall_replays .init base (wrapperInitSite t) enteredT.2.1 callTextT enteredT.2.2).2
  obtain ⟨_, callS, callT, callCount⟩ := wrapperCall_linkedTracePublic_count .init enteredS.2.1 enteredT.2.1
    callTextS callTextT enteredS.2.2 enteredT.2.2 argsSP
  have sameSP := viewS.stack.trans (argsSP.trans viewT.stack.symm)
  have same := wrapperInitSame (viewS.entry.trans viewT.entry.symm) sameSP (initContext s) (initContext t)
    (viewS.link.trans viewT.link.symm)
  obtain ⟨_, runS, runT⟩ := seedInit_tracePublic a.operands b.operands viewS.entry viewT.entry a.text b.text
    (viewS.status.trans enteredS.2.2) (viewT.status.trans enteredT.2.2) same
  have resultS := Crypto.SHA512.ARM64.arm_effect (wrapperInitEntry s) a.operands
  have resultT := Crypto.SHA512.ARM64.arm_effect (wrapperInitEntry t) b.operands
  have form := localLinked seedInit_localForms
  refine ⟨_, ((saveS.append argsS).append callS).append (LinkedReplay.from runS form),
    ((saveT.append argsT).append callT).append (LinkedReplay.from runT form),
    resultS.2.2.1.trans viewS.link, resultT.2.2.1.trans viewT.link,
    resultS.2.2.2.1.trans (sameSP.trans resultT.2.2.2.1.symm), ?_⟩
  have localBound : SeedRoutine.wrapper.save.length + wrapperInitArgs.length + 1 + Crypto.SHA512.ARM64Ops.length ≤ 128 := by decide +kernel
  simp only [List.length_append, argsCount, callCount, saveCount
    , runS.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  omega

private theorem wrapperCode {base : Word} (call : Invocation base) :
    (seedWrapperProgram base).CodeLoaded call.view.mem := by
  apply call.codeSlice (seedWrapperProgram base) 0 (by change base = base + 0#64; simp)
  · change (seedWrapperProgram 0#64).code.length ≤ 2256
    decide +kernel
  · exact call.caller.image.wrapper

set_option maxRecDepth 8192 in
theorem callerUpdateFront_trace {base : Word} (left right : Invocation base)
    (sp : left.view.sp = right.view.sp) :
    ∃ events, LinkedReplay left.view events (updateSaved (wrapperUpdateEntry left.view)) ∧
      LinkedReplay right.view events (updateSaved (wrapperUpdateEntry right.view)) ∧ events.length ≤ 256 := by
  let s := left.view
  let t := right.view
  have ca := callerInitStages left
  have cb := callerInitStages right
  have la := callerUpdateStage left
  have lb := callerUpdateStage right
  have fa := callerUpdateFront left
  have fb := callerUpdateFront right
  have ta := wrapperCode left
  have tb := wrapperCode right
  obtain ⟨_, initS, initT, pcS, pcT, sameSP, initCount⟩ :=
    wrapper_traceThroughInit_count ca cb left.caller.entry right.caller.entry ta tb
      left.caller.running right.caller.running sp
  have armS := Crypto.SHA512.ARM64.arm_effect (wrapperInitEntry s) ca.operands
  have armT := Crypto.SHA512.ARM64.arm_effect (wrapperInitEntry t) cb.operands
  have liveS := armS.2.2.2.2.trans ca.status
  have liveT := armT.2.2.2.2.trans cb.status
  have pa := nextArguments_control (wrapperInitialized s)
  have pb := nextArguments_control (wrapperInitialized t)
  have initTextS := initS.keepsCode ta
  have initTextT := initT.keepsCode tb
  obtain ⟨_, writeS, writeT, argSP, _, argsCount⟩ := wrapperArgs_linkedTracePublic_count wrapperArgs_decodes.2.1
    (by decide +kernel) (by decide +kernel) pcS pcT initTextS initTextT
    (pa.1.2.trans liveS) (pb.1.2.trans liveT) sameSP
  have siteS : (wrapperUpdateSite s).pc = base + 56#64 := by
    rw [show (wrapperUpdateSite s).pc = _ from pa.1.1, pcS, BitVec.add_assoc]
    rfl
  have siteT : (wrapperUpdateSite t).pc = base + 56#64 := by
    rw [show (wrapperUpdateSite t).pc = _ from pb.1.1, pcT, BitVec.add_assoc]
    rfl
  obtain ⟨_, callS, callT, callCount⟩ := wrapperCall_linkedTracePublic_count .update siteS siteT
    (writeS.keepsCode initTextS) (writeT.keepsCode initTextT)
    (pa.1.2.trans liveS) (pb.1.2.trans liveT) argSP
  let u := wrapperUpdateEntry s
  let v := wrapperUpdateEntry t
  have nativeS := seedFrame_enter .update u fa.frame
  have nativeT := seedFrame_enter .update v fb.frame
  have updateSP := la.stack.trans ((congrArg (fun p : Word => p - 304#64) sp).trans lb.stack.symm)
  have checked := (seedFrames_decodes .update).1
  obtain ⟨save, saveS⟩ := fragment_replay checked
    (show u.pc = base + 160#64 + BitVec.ofNat 64 0 from by simpa using la.pc) la.text
    (nativeS.status.trans la.running)
  obtain ⟨_, saveT⟩ := fragment_replay checked
    (show v.pc = base + 160#64 + BitVec.ofNat 64 0 from by simpa using lb.pc) lb.text
    (nativeT.status.trans lb.running)
  have same := saveS.decoded_events.trans
    ((seedFrame_savePublic .update fa.frame fb.frame (la.pc.trans lb.pc.symm) updateSP).trans saveT.decoded_events.symm)
  have safe := localLinked (checkStraightLine_permitted checked)
  refine ⟨_, ((initS.append writeS).append callS).append (LinkedReplay.from saveS safe),
    ((initT.append writeT).append callT).append (same.symm ▸ LinkedReplay.from saveT safe), ?_⟩
  have limit : wrapperUpdateArgs.length + SeedRoutine.update.save.length ≤ 64 := by decide +kernel
  simp only [List.length_append, argsCount, callCount, saveS.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  omega

end Crypto.SHA512OneShot.ARM64
