import Proofs.Ed25519PublicKey.ARM64SHA512WrapperControlTrace
import Proofs.Ed25519PublicKey.ARM64SHA512SeedFinalTrace
import Proofs.SHA512Block.ARM64SeedInitTrace
import Proofs.SHA512Block.ARM64SeedUpdateTrace
import Proofs.SHA512Block.ARM64SeedWrapperHash
import Proofs.SHA512Block.ARM64SeedWrapperDescriptor
import Proofs.SHA512Block.ARM64SeedWrapperOutput

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem doneRunning {s out es} (r : LinkedReplay s es out) : out.status = .Running := by
  induction r with
  | nil _ running => exact running
  | step _ _ _ _ _ ih => exact ih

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

theorem wrapper_traceThroughInit_count {base : Word} {s t : Arm64.State}
    (a : WrapperPlacement base s) (b : WrapperPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (wrapperInitialized s) ∧ LinkedReplay t es (wrapperInitialized t) ∧
      (wrapperInitialized s).pc = base + 48#64 ∧ (wrapperInitialized t).pc = base + 48#64 ∧
      (wrapperInitialized s).sp = (wrapperInitialized t).sp ∧ es.length ≤ 128 := by
  obtain ⟨_, saveS, saveT, saveCount⟩ := wrapperSave_linkedTracePublic_count a.entryFrame b.entryFrame pcS pcT textS textT liveS liveT sp
  let u := wrapperSaved s
  let v := wrapperSaved t
  have frameS := seedFrame_enter .wrapper s a.entryFrame
  have frameT := seedFrame_enter .wrapper t b.entryFrame
  have savedSP : u.sp = v.sp := frameS.stack.trans ((congrArg (fun p => p - 96#64 - SeedRoutine.wrapper.locals)
    sp).trans frameT.stack.symm)
  have beforeS := (wrapperSaved_pc s a.entryFrame).trans (congrArg (· + 32#64) pcS)
  have beforeT := (wrapperSaved_pc t b.entryFrame).trans (congrArg (· + 32#64) pcT)
  have enteredS := wrapperStart_replays base s a.entryFrame pcS textS liveS
  have enteredT := wrapperStart_replays base t b.entryFrame pcT textT liveT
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
  obtain ⟨_, runS, runT⟩ := seedInit_tracePublic a.init b.init viewS.entry viewT.entry a.initText b.initText
    (viewS.status.trans enteredS.2.2) (viewT.status.trans enteredT.2.2) same
  have resultS := Crypto.SHA512.ARM64.arm_effect (wrapperInitEntry s) a.init
  have resultT := Crypto.SHA512.ARM64.arm_effect (wrapperInitEntry t) b.init
  have form := localLinked seedInit_localForms
  refine ⟨_, ((saveS.append argsS).append callS).append (LinkedReplay.from runS form),
    ((saveT.append argsT).append callT).append (LinkedReplay.from runT form),
    resultS.2.2.1.trans viewS.link, resultT.2.2.1.trans viewT.link,
    resultS.2.2.2.1.trans (sameSP.trans resultT.2.2.2.1.symm), ?_⟩
  have localBound : SeedRoutine.wrapper.save.length + wrapperInitArgs.length + 1 + Crypto.SHA512.ARM64Ops.length ≤ 128 := by decide +kernel
  simp only [List.length_append, argsCount, callCount, saveCount
    , runS.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  omega

set_option maxRecDepth 8192 in
theorem wrapper_traceThroughInit {base : Word} {s t : Arm64.State}
    (a : WrapperPlacement base s) (b : WrapperPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (wrapperInitialized s) ∧ LinkedReplay t es (wrapperInitialized t) ∧
      (wrapperInitialized s).pc = base + 48#64 ∧ (wrapperInitialized t).pc = base + 48#64 ∧
      (wrapperInitialized s).sp = (wrapperInitialized t).sp := by
  obtain ⟨es, a', b', pcA, pcB, st, _⟩ := wrapper_traceThroughInit_count a b pcS pcT textS textT liveS liveT sp
  exact ⟨es, a', b', pcA, pcB, st⟩

private theorem wrapperUpdated_offset {base : Word} {s : Arm64.State} (a : WrapperPlacement base s)
    (descriptor : s.readReg64 .x0 = s.sp) (off : s.mem.read64 (s.sp + 8#64) = 24#64) :
    (updateSaved (wrapperUpdateEntry s)).mem.read64 ((wrapperUpdateEntry s).readReg64 .x1 + 8#64) = 24#64 := by
  have bound := wrapperDescriptor_atUpdate a descriptor
  have atEntry : (wrapperUpdateEntry s).mem.read64 (s.sp + 8#64) = 24#64 := by
    rw [← off]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact bound.2.2 ⟨8 + j.val, by have := j.isLt; omega⟩
  rw [bound.2.1]
  exact updateSaved_descriptorOffset _ a.update s.sp bound.1 atEntry

private theorem wrapperUpdate_argsTrace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 48#64) (pcT : t.pc = base + 48#64)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (aliveS : (runDecoded wrapperUpdateArgs s).status = .Running)
    (aliveT : (runDecoded wrapperUpdateArgs t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded wrapperUpdateArgs s) ∧ LinkedReplay t es (runDecoded wrapperUpdateArgs t) ∧
      (runDecoded wrapperUpdateArgs s).sp = (runDecoded wrapperUpdateArgs t).sp ∧
      (runDecoded wrapperUpdateArgs s).pc = (runDecoded wrapperUpdateArgs t).pc ∧ es.length = wrapperUpdateArgs.length :=
  wrapperArgs_linkedTracePublic_count wrapperArgs_decodes.2.1 (by decide +kernel) (by decide +kernel)
    pcS pcT textS textT aliveS aliveT sp

private theorem wrapperUpdate_callPC {base : Word} {s : Arm64.State}
    (pc : (wrapperInitialized s).pc = base + 48#64) : (wrapperUpdateSite s).pc = base + 56#64 := by
  rw [show (wrapperUpdateSite s).pc = _ from (nextArguments_control (wrapperInitialized s)).1.1,
    pc, BitVec.add_assoc]
  rfl

private theorem wrapperUpdate_local : seedUpdateTraceCode.all Crypto.Poly1305.ARM64.localInstruction = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem wrapper_traceUpdate_count {base : Word} {s t : Arm64.State}
    (a : WrapperPlacement base s) (b : WrapperPlacement base t)
    (pcS : (wrapperInitialized s).pc = base + 48#64) (pcT : (wrapperInitialized t).pc = base + 48#64)
    (liveS : (wrapperInitialized s).status = .Running) (liveT : (wrapperInitialized t).status = .Running)
    (initSP : (wrapperInitialized s).sp = (wrapperInitialized t).sp) (sp : s.sp = t.sp)
    (descS : s.readReg64 .x0 = s.sp) (descT : t.readReg64 .x0 = t.sp)
    (offsetS : s.mem.read64 (s.sp + 8#64) = 24#64) (offsetT : t.mem.read64 (t.sp + 8#64) = 24#64) :
    ∃ es, LinkedReplay (wrapperInitialized s) es (wrapperUpdated s) ∧
      LinkedReplay (wrapperInitialized t) es (wrapperUpdated t) ∧
      (wrapperUpdated s).pc = base + 60#64 ∧ (wrapperUpdated t).pc = base + 60#64 ∧
      (wrapperUpdated s).sp = (wrapperUpdated t).sp ∧ es.length ≤ 1024 := by
  have argsLiveS := (nextArguments_control (wrapperInitialized s)).1.2.trans liveS
  have argsLiveT := (nextArguments_control (wrapperInitialized t)).1.2.trans liveT
  obtain ⟨_, argsS, argsT, argsSP, _, argsCount⟩ := wrapperUpdate_argsTrace pcS pcT a.afterInitText b.afterInitText
    argsLiveS argsLiveT initSP
  have callTextS := argsS.keepsCode a.afterInitText
  have callTextT := argsT.keepsCode b.afterInitText
  have callPCs := wrapperUpdate_callPC pcS
  have callPCt := wrapperUpdate_callPC pcT
  have viewS := (wrapperCall_replays .update base (wrapperUpdateSite s) callPCs callTextS argsLiveS).2
  have viewT := (wrapperCall_replays .update base (wrapperUpdateSite t) callPCt callTextT argsLiveT).2
  obtain ⟨_, callS, callT, callCount⟩ := wrapperCall_linkedTracePublic_count .update callPCs callPCt
    callTextS callTextT argsLiveS argsLiveT argsSP
  have sameSP := viewS.stack.trans (argsSP.trans viewT.stack.symm)
  have hash := (contextUpdate s).trans (sameSP.trans (contextUpdate t).symm)
  have desc := (wrapperDescriptor_atUpdate a descS).2.1.trans (sp.trans (wrapperDescriptor_atUpdate b descT).2.1.symm)
  have offset := (wrapperUpdated_offset a descS offsetS).trans (wrapperUpdated_offset b descT offsetT).symm
  obtain ⟨_, runS, runT⟩ := seedUpdate_tracePublic a.update b.update viewS.entry viewT.entry a.updateText b.updateText
    (viewS.status.trans argsLiveS) (viewT.status.trans argsLiveT) sameSP hash desc offset (viewS.link.trans viewT.link.symm)
  have abiS := seedFrame_leave .update (wrapperUpdateEntry s) _ a.update.epilogue
  have abiT := seedFrame_leave .update (wrapperUpdateEntry t) _ b.update.epilogue
  have form := localLinked wrapperUpdate_local
  refine ⟨_, (argsS.append callS).append (LinkedReplay.from runS form),
    (argsT.append callT).append (LinkedReplay.from runT form),
    abiS.returns.trans viewS.link, abiT.returns.trans viewT.link,
    abiS.stack.trans (sameSP.trans abiT.stack.symm), ?_⟩
  have localBound : wrapperUpdateArgs.length + 1 + seedUpdateTraceCode.length ≤ 1024 := by decide +kernel
  simp only [List.length_append, argsCount, callCount
    , runS.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  omega

set_option maxRecDepth 8192 in
theorem wrapper_traceUpdate {base : Word} {s t : Arm64.State}
    (a : WrapperPlacement base s) (b : WrapperPlacement base t)
    (pcS : (wrapperInitialized s).pc = base + 48#64) (pcT : (wrapperInitialized t).pc = base + 48#64)
    (liveS : (wrapperInitialized s).status = .Running) (liveT : (wrapperInitialized t).status = .Running)
    (initSP : (wrapperInitialized s).sp = (wrapperInitialized t).sp) (sp : s.sp = t.sp)
    (descS : s.readReg64 .x0 = s.sp) (descT : t.readReg64 .x0 = t.sp)
    (offsetS : s.mem.read64 (s.sp + 8#64) = 24#64) (offsetT : t.mem.read64 (t.sp + 8#64) = 24#64) :
    ∃ es, LinkedReplay (wrapperInitialized s) es (wrapperUpdated s) ∧
      LinkedReplay (wrapperInitialized t) es (wrapperUpdated t) ∧
      (wrapperUpdated s).pc = base + 60#64 ∧ (wrapperUpdated t).pc = base + 60#64 ∧
      (wrapperUpdated s).sp = (wrapperUpdated t).sp := by
  obtain ⟨es, a', b', pcA, pcB, st, _⟩ := wrapper_traceUpdate_count a b pcS pcT liveS liveT initSP sp descS descT offsetS offsetT
  exact ⟨es, a', b', pcA, pcB, st⟩

private theorem wrapperFinal_argsTrace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 60#64) (pcT : t.pc = base + 60#64)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (aliveS : (runDecoded wrapperFinalArgs s).status = .Running)
    (aliveT : (runDecoded wrapperFinalArgs t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded wrapperFinalArgs s) ∧ LinkedReplay t es (runDecoded wrapperFinalArgs t) ∧
      (runDecoded wrapperFinalArgs s).sp = (runDecoded wrapperFinalArgs t).sp ∧
      (runDecoded wrapperFinalArgs s).pc = (runDecoded wrapperFinalArgs t).pc ∧ es.length = wrapperFinalArgs.length :=
  wrapperArgs_linkedTracePublic_count wrapperArgs_decodes.2.2.1 (by decide +kernel) (by decide +kernel)
    pcS pcT textS textT aliveS aliveT sp

private theorem wrapperFinal_callPC {base : Word} {s : Arm64.State}
    (pc : (wrapperUpdated s).pc = base + 60#64) : (wrapperFinalSite s).pc = base + 68#64 := by
  rw [show (wrapperFinalSite s).pc = _ from (nextArguments_control (wrapperUpdated s)).2.1,
    pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem wrapper_traceFinal_count {base : Word} {s t : Arm64.State}
    (a : WrapperPlacement base s) (b : WrapperPlacement base t)
    (pcS : (wrapperUpdated s).pc = base + 60#64) (pcT : (wrapperUpdated t).pc = base + 60#64)
    (liveS : (wrapperUpdated s).status = .Running) (liveT : (wrapperUpdated t).status = .Running)
    (sp : (wrapperUpdated s).sp = (wrapperUpdated t).sp) (dst : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ es, LinkedReplay (wrapperUpdated s) es (wrapperFinalized s) ∧
      LinkedReplay (wrapperUpdated t) es (wrapperFinalized t) ∧
      (wrapperFinalized s).pc = base + 72#64 ∧ (wrapperFinalized t).pc = base + 72#64 ∧
      (wrapperFinalized s).sp = (wrapperFinalized t).sp ∧ es.length ≤ 16768 := by
  have argsLiveS := (nextArguments_control (wrapperUpdated s)).2.2.trans liveS
  have argsLiveT := (nextArguments_control (wrapperUpdated t)).2.2.trans liveT
  obtain ⟨_, argsS, argsT, argsSP, _, argsCount⟩ := wrapperFinal_argsTrace pcS pcT a.afterUpdateText b.afterUpdateText
    argsLiveS argsLiveT sp
  have callTextS := argsS.keepsCode a.afterUpdateText
  have callTextT := argsT.keepsCode b.afterUpdateText
  have callPCs := wrapperFinal_callPC pcS
  have callPCt := wrapperFinal_callPC pcT
  have viewS := (wrapperCall_replays .finalize base (wrapperFinalSite s) callPCs callTextS argsLiveS).2
  have viewT := (wrapperCall_replays .finalize base (wrapperFinalSite t) callPCt callTextT argsLiveT).2
  obtain ⟨_, callS, callT, callCount⟩ := wrapperCall_linkedTracePublic_count .finalize callPCs callPCt
    callTextS callTextT argsLiveS argsLiveT argsSP
  have finalLiveS := viewS.status.trans argsLiveS
  have finalLiveT := viewT.status.trans argsLiveT
  have sameSP := viewS.stack.trans (argsSP.trans viewT.stack.symm)
  have ctx := (contextFinal s).1.trans (sp.trans (contextFinal t).1.symm)
  have output := (wrapperFinal_destination a).trans (dst.trans (wrapperFinal_destination b).symm)
  obtain ⟨_, runS, runT, ranCount⟩ := seedFinal_linkedTracePublic_count a.finalize b.finalize viewS.entry viewT.entry
    a.finalText b.finalText finalLiveS finalLiveT sameSP ctx output (viewS.link.trans viewT.link.symm)
  have abiS := (seedFinal_replays _ _ a.finalize viewS.entry a.finalText finalLiveS).abi
  have abiT := (seedFinal_replays _ _ b.finalize viewT.entry b.finalText finalLiveT).abi
  refine ⟨_, (argsS.append callS).append runS, (argsT.append callT).append runT,
    abiS.returns.trans viewS.link, abiT.returns.trans viewT.link,
    abiS.stack.trans (sameSP.trans abiT.stack.symm), ?_⟩
  have localBound : wrapperFinalArgs.length + 1 ≤ 128 := by decide +kernel
  simp only [List.length_append, argsCount, callCount
    ]
  omega

set_option maxRecDepth 8192 in
theorem wrapper_traceFinal {base : Word} {s t : Arm64.State}
    (a : WrapperPlacement base s) (b : WrapperPlacement base t)
    (pcS : (wrapperUpdated s).pc = base + 60#64) (pcT : (wrapperUpdated t).pc = base + 60#64)
    (liveS : (wrapperUpdated s).status = .Running) (liveT : (wrapperUpdated t).status = .Running)
    (sp : (wrapperUpdated s).sp = (wrapperUpdated t).sp) (dst : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ es, LinkedReplay (wrapperUpdated s) es (wrapperFinalized s) ∧
      LinkedReplay (wrapperUpdated t) es (wrapperFinalized t) ∧
      (wrapperFinalized s).pc = base + 72#64 ∧ (wrapperFinalized t).pc = base + 72#64 ∧
      (wrapperFinalized s).sp = (wrapperFinalized t).sp := by
  obtain ⟨es, a', b', pcA, pcB, st, _⟩ := wrapper_traceFinal_count a b pcS pcT liveS liveT sp dst
  exact ⟨es, a', b', pcA, pcB, st⟩

private theorem wrapperFinish_tracePublic {base : Word} {s t u v : Arm64.State}
    (a : SeedFrameReturn .wrapper s (runDecoded seedStatusZero u))
    (b : SeedFrameReturn .wrapper t (runDecoded seedStatusZero v))
    (pcS : u.pc = base + 72#64) (pcT : v.pc = base + 72#64)
    (textS : (seedWrapperProgram base).CodeLoaded u.mem) (textT : (seedWrapperProgram base).CodeLoaded v.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr) (endSP : u.sp = v.sp) :
    ∃ es, LinkedReplay u es (runDecoded SeedRoutine.wrapper.restore (runDecoded seedStatusZero u)) ∧
      LinkedReplay v es (runDecoded SeedRoutine.wrapper.restore (runDecoded seedStatusZero v)) ∧ es.length ≤ 128 := by
  obtain ⟨_, zeroS, zeroT, _, samePC, zeroCount⟩ :=
    wrapperArgs_linkedTracePublic_count wrapperArgs_decodes.2.2.2 (by decide +kernel) (by decide +kernel)
      pcS pcT textS textT (a.status.trans liveS) (b.status.trans liveT) endSP
  have restorePC {x : Arm64.State} (pc : x.pc = base + 72#64) :
      (runDecoded seedStatusZero x).pc = base + 76#64 := by
    change x.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have readyS := (seedFrame_leave .wrapper s _ a).status.trans liveS
  have readyT := (seedFrame_leave .wrapper t _ b).status.trans liveT
  have checked := (seedFrames_decodes .wrapper).2
  obtain ⟨_, tailS⟩ := Crypto.Poly1305.ARM64.fragment_replay checked (restorePC pcS) (zeroS.keepsCode textS) readyS
  obtain ⟨_, tailT⟩ := Crypto.Poly1305.ARM64.fragment_replay checked (restorePC pcT) (zeroT.keepsCode textT) readyT
  have same := tailS.decoded_events.trans
    ((seedFrame_restorePublic .wrapper a b samePC sp lr).trans tailT.decoded_events.symm)
  have forms := localLinked (Crypto.Poly1305.ARM64.checkStraightLine_permitted checked)
  exact ⟨_, zeroS.append (LinkedReplay.from tailS forms), zeroT.append (same.symm ▸ LinkedReplay.from tailT forms),
    by simp only [List.length_append, zeroCount, tailS.decoded_events,
      Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel⟩

private theorem wrapperReturned_shape (s : Arm64.State) :
    wrapperReturned s = runDecoded SeedRoutine.wrapper.restore (runDecoded seedStatusZero (wrapperFinalized s)) := rfl

set_option maxRecDepth 8192 in
theorem seedWrapper_linkedTracePublic_count {base : Word} {s t : Arm64.State}
    (a : WrapperPlacement base s) (b : WrapperPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (descS : s.readReg64 .x0 = s.sp) (descT : t.readReg64 .x0 = t.sp)
    (offsetS : s.mem.read64 (s.sp + 8#64) = 24#64) (offsetT : t.mem.read64 (t.sp + 8#64) = 24#64) :
    ∃ es, LinkedReplay s es (wrapperReturned s) ∧ LinkedReplay t es (wrapperReturned t) ∧ es.length ≤ 18048 := by
  obtain ⟨_, initS, initT, upPCs, upPCt, initSP, initCount⟩ := wrapper_traceThroughInit_count a b pcS pcT textS textT liveS liveT sp
  obtain ⟨_, updateS, updateT, finPCs, finPCt, updateSP, updateCount⟩ := wrapper_traceUpdate_count a b upPCs upPCt
    (doneRunning initS) (doneRunning initT) initSP sp descS descT offsetS offsetT
  obtain ⟨_, finalS, finalT, endPCs, endPCt, endSP, finalCount⟩ := wrapper_traceFinal_count a b finPCs finPCt
    (doneRunning updateS) (doneRunning updateT) updateSP dst
  obtain ⟨_, finishS, finishT, finishCount⟩ := wrapperFinish_tracePublic a.finalFrame b.finalFrame endPCs endPCt
    a.afterFinalText b.afterFinalText liveS liveT sp lr endSP
  rw [wrapperReturned_shape s, wrapperReturned_shape t]
  exact ⟨_, ((initS.append updateS).append finalS).append finishS,
    ((initT.append updateT).append finalT).append finishT, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem seedWrapper_linkedTracePublic {base : Word} {s t : Arm64.State}
    (a : WrapperPlacement base s) (b : WrapperPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (descS : s.readReg64 .x0 = s.sp) (descT : t.readReg64 .x0 = t.sp)
    (offsetS : s.mem.read64 (s.sp + 8#64) = 24#64) (offsetT : t.mem.read64 (t.sp + 8#64) = 24#64) :
    ∃ es, LinkedReplay s es (wrapperReturned s) ∧ LinkedReplay t es (wrapperReturned t) := by
  obtain ⟨es, a', b', _⟩ := seedWrapper_linkedTracePublic_count a b pcS pcT textS textT liveS liveT sp dst lr descS descT offsetS offsetT
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
