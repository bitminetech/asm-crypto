import Proofs.Ed25519PublicKey.ARM64ExpandControlTrace
import Proofs.Ed25519PublicKey.ARM64CallerExpandData
import Proofs.Ed25519PublicKey.ARM64SHA512SeedWrapperTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (seedFrame_leave)

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

structure ExpandTraceInvocation (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  decoded : ExpandPlacement windows base s
  frame : SnapshotFrameGrant s
  header : ExpandHeaderGrant (expandSaved s)
  payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24

private theorem expandArgs_trace {windows : Bool} {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 84#64) (pcT : t.pc = base + 84#64)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : (runDecoded expandHashArgs s).status = .Running)
    (liveT : (runDecoded expandHashArgs t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded expandHashArgs s) ∧ LinkedReplay t es (runDecoded expandHashArgs t) ∧
      (runDecoded expandHashArgs s).sp = (runDecoded expandHashArgs t).sp ∧ es.length = expandHashArgs.length := by
  have same : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  obtain ⟨es, a, b, done, count⟩ := expandFragment_tracePublic_count (expand_decodes windows).2.2.2.1
    (by decide +kernel) (by decide +kernel) pcS pcT textS textT liveS liveT same
  exact ⟨es, a, b, done.stack, count⟩

private theorem expandHeader_keepsSource (s : Arm64.State) :
    (expandHeader s).readReg64 .x1 = s.readReg64 .x1 :=
  ((decoded_register_frame (· == 1) expandDescriptorHeader (expandSaved s) (by decide +kernel)).regs 1
    (by decide)).trans (expandSaved_seedPointer s)

set_option maxRecDepth 8192 in
theorem expand_traceToCall_count {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : ExpandTraceInvocation windows base s) (b : ExpandTraceInvocation windows base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (source : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ es, LinkedReplay s es (expandCallSite s) ∧ LinkedReplay t es (expandCallSite t) ∧
      (expandCallSite s).sp = (expandCallSite t).sp ∧
      (expandSHAEntry windows s).sp = (expandSHAEntry windows t).sp ∧ es.length ≤ 128 := by
  obtain ⟨_, saveS, saveT, saveCount⟩ := expandSave_tracePublic_count a.frame b.frame pcS pcT textS textT
    a.decoded.savedLive b.decoded.savedLive sp
  have savedSame := (expandSaved_sp s a.frame).trans ((congrArg (· - 160#64) sp).trans (expandSaved_sp t b.frame).symm)
  have savedTextS := saveS.keepsCode textS
  have savedTextT := saveT.keepsCode textT
  obtain ⟨_, headerS, headerT, headerSP, headerCount⟩ := expandHeader_tracePublic_count a.decoded.savedPC b.decoded.savedPC
    savedTextS savedTextT a.decoded.headerLive b.decoded.headerLive savedSame
  have headerSource := (expandHeader_keepsSource s).trans (source.trans (expandHeader_keepsSource t).symm)
  have headTextS := headerS.keepsCode savedTextS
  have headTextT := headerT.keepsCode savedTextT
  obtain ⟨_, payloadS, payloadT, payloadCount⟩ := expandPayload_tracePublic_count a.payload b.payload a.decoded.headerPC b.decoded.headerPC
    headTextS headTextT a.decoded.payloadLive b.decoded.payloadLive headerSP headerSource
  have payloadStack {q : Arm64.State} (r : ExpandTraceInvocation windows base q) :
      (expandPayload q).sp = (expandHeader q).sp :=
    (expandPayload_stack q r.payload).trans (expandPayloadEntry_effect q).1
  have payloadSP := (payloadStack a).trans (headerSP.trans (payloadStack b).symm)
  obtain ⟨_, argsS, argsT, argsSP, argsCount⟩ := expandArgs_trace a.decoded.payloadPC b.decoded.payloadPC
    (payloadS.keepsCode headTextS) (payloadT.keepsCode headTextT) a.decoded.siteLive b.decoded.siteLive payloadSP
  exact ⟨_, ((saveS.append headerS).append payloadS).append argsS,
    ((saveT.append headerT).append payloadT).append argsT, argsSP,
    (expandArgumentStack windows s).trans (payloadSP.trans (expandArgumentStack windows t).symm),
    by simp only [List.length_append, saveCount, headerCount, payloadCount, argsCount]; decide +kernel⟩

private theorem expandCall_events (windows : Bool) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (expandCall windows) s = instructionObservation (expandCall windows) t := by
  cases windows <;> change
    (⟨s.pc, s.pc + _, s.sp, s.sp, []⟩ : InstructionObservation) =
    ⟨t.pc, t.pc + _, t.sp, t.sp, []⟩ <;> rw [pc, sp]

private theorem expandCall_trace {windows : Bool} {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 92#64) (pcT : t.pc = base + 92#64)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded [expandCall windows] s) ∧
      LinkedReplay t es (runDecoded [expandCall windows] t) ∧ es.length = 1 := by
  have a := (expandCall_replays windows base s pcS textS liveS).1
  have b := (expandCall_replays windows base t pcT textT liveT).1
  have forms : [expandCall windows].all linkedInstruction = true := by cases windows <;> decide +kernel
  have same : [instructionObservation (expandCall windows) s] = [instructionObservation (expandCall windows) t] :=
    congrArg (fun x => [x]) (expandCall_events windows (pcS.trans pcT.symm) sp)
  exact ⟨_, LinkedReplay.from a forms, same.symm ▸ LinkedReplay.from b forms, rfl⟩

private theorem expandClamp_trace {windows : Bool} {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 96#64) (pcT : t.pc = base + 96#64)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : (runDecoded expandClamp s).status = .Running)
    (liveT : (runDecoded expandClamp t).status = .Running)
    (sp : s.sp = t.sp) (dst : clampOutput s = clampOutput t) :
    ∃ es, LinkedReplay s es (runDecoded expandClamp s) ∧ LinkedReplay t es (runDecoded expandClamp t) ∧ es.length = expandClamp.length := by
  have same : PublicRegisters [19#5] s t := ⟨pcS.trans pcT.symm, sp, by
    intro r h
    simp only [List.mem_singleton] at h
    subst r
    exact dst⟩
  obtain ⟨es, a, b, _, count⟩ := expandFragment_tracePublic_count (expand_decodes windows).2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) pcS pcT textS textT liveS liveT same
  exact ⟨es, a, b, count⟩

private theorem expandRestore_trace {windows : Bool} {base : Word} {s t u v : Arm64.State}
    (a : ExpandTailFrame s u) (b : ExpandTailFrame t v)
    (pcS : u.pc = base + 124#64) (pcT : v.pc = base + 124#64)
    (textS : (expandProgram windows base).CodeLoaded u.mem) (textT : (expandProgram windows base).CodeLoaded v.mem)
    (liveS : (runDecoded expandRestore u).status = .Running)
    (liveT : (runDecoded expandRestore v).status = .Running)
    (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay u es (runDecoded expandRestore u) ∧ LinkedReplay v es (runDecoded expandRestore v) ∧ es.length = expandRestore.length := by
  have restore {x y : Arm64.State} (h : ExpandTailFrame x y) : y.sp + 64#64 = x.sp - 96#64 := by
    rw [h.stack, BitVec.sub_add_cancel]
  have sameSP := a.stack.trans ((congrArg (fun p => p - 96#64 - 64#64) sp).trans b.stack.symm)
  have linkS : u.mem.read64 (u.sp + 64#64 + 8#64) = s.readReg64 .lr := by
    rw [restore a]
    exact a.words ⟨1, by decide⟩
  have linkT : v.mem.read64 (v.sp + 64#64 + 8#64) = t.readReg64 .lr := by
    rw [restore b]
    exact b.words ⟨1, by decide⟩
  have same : decodedEvents expandRestore u = decodedEvents expandRestore v := by
    apply callerLeave_tracePublic 64 (pcS.trans pcT.symm) sameSP
    · change ((u.sp + 64#64) &&& 15#64 == 0#64) = true
      rw [restore a]
      exact beq_iff_eq.mpr a.aligned
    · change ((v.sp + 64#64) &&& 15#64 == 0#64) = true
      rw [restore b]
      exact beq_iff_eq.mpr b.aligned
    · intro i
      change u.mem.canRead (u.sp + 64#64 + _) 8 = true
      rw [restore a]
      exact a.read i
    · intro i
      change v.mem.canRead (v.sp + 64#64 + _) 8 = true
      rw [restore b]
      exact b.read i
    · exact linkS.trans (lr.trans linkT.symm)
  have checked := (expand_decodes windows).2.2.2.2.2.2
  obtain ⟨es, first⟩ := fragment_replay checked pcS textS liveS
  obtain ⟨_, second⟩ := fragment_replay checked pcT textT liveT
  have obs := first.decoded_events.trans (same.trans second.decoded_events.symm)
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from first forms, obs.symm ▸ LinkedReplay.from second forms,
    by rw [first.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

set_option maxRecDepth 8192 in
private theorem expand_traceHash {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : ExpandTraceInvocation windows base s) (b : ExpandTraceInvocation windows base t)
    (textS : (expandProgram windows base).CodeLoaded (expandCallSite s).mem)
    (textT : (expandProgram windows base).CodeLoaded (expandCallSite t).mem)
    (argSP : (expandCallSite s).sp = (expandCallSite t).sp)
    (shaSP : (expandSHAEntry windows s).sp = (expandSHAEntry windows t).sp)
    (dst : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ es, LinkedReplay (expandCallSite s) es (expandDigest windows s) ∧
      LinkedReplay (expandCallSite t) es (expandDigest windows t) ∧
      (expandDigest windows s).pc = base + 96#64 ∧ (expandDigest windows t).pc = base + 96#64 ∧
      (expandDigest windows s).sp = (expandDigest windows t).sp ∧
      clampOutput (expandDigest windows s) = clampOutput (expandDigest windows t) ∧ es.length ≤ 18049 := by
  obtain ⟨_, callS, callT, callCount⟩ := expandCall_trace a.decoded.sitePC b.decoded.sitePC textS textT
    a.decoded.siteLive b.decoded.siteLive argSP
  have viewS := (expandCall_replays windows base (expandCallSite s) a.decoded.sitePC textS a.decoded.siteLive).2
  have viewT := (expandCall_replays windows base (expandCallSite t) b.decoded.sitePC textT b.decoded.siteLive).2
  have descS := (expandArgumentDescriptor windows s).trans (expandArgumentStack windows s).symm
  have descT := (expandArgumentDescriptor windows t).trans (expandArgumentStack windows t).symm
  have offsetS := expandDescriptorOffset windows s a.header a.payload
  have offsetT := expandDescriptorOffset windows t b.header b.payload
  have wrapperDst := (expandSHAEntry_destination windows s).1.trans (dst.trans (expandSHAEntry_destination windows t).1.symm)
  obtain ⟨_, hashS, hashT, hashCount⟩ := seedWrapper_linkedTracePublic_count a.decoded.wrapper b.decoded.wrapper
    viewS.target viewT.target a.decoded.wrapperText b.decoded.wrapperText (viewS.live.trans a.decoded.siteLive)
    (viewT.live.trans b.decoded.siteLive) shaSP wrapperDst (viewS.link.trans viewT.link.symm)
    descS descT (descS ▸ offsetS) (descT ▸ offsetT)
  have abiS := seedFrame_leave .wrapper (expandSHAEntry windows s) _ a.decoded.wrapper.finalFrame
  have abiT := seedFrame_leave .wrapper (expandSHAEntry windows t) _ b.decoded.wrapper.finalFrame
  have destS := (abiS.registers ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2
  have destT := (abiT.registers ⟨2, by decide⟩).trans (expandSHAEntry_destination windows t).2
  exact ⟨_, callS.append hashS, callT.append hashT, abiS.returns.trans viewS.link, abiT.returns.trans viewT.link,
    abiS.stack.trans (shaSP.trans abiT.stack.symm), destS.trans (dst.trans destT.symm), by rw [List.length_append, callCount]; omega⟩

set_option maxRecDepth 8192 in
theorem expand_linkedTracePublic_count {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : ExpandTraceInvocation windows base s) (b : ExpandTraceInvocation windows base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (dst : s.readReg64 .x0 = t.readReg64 .x0) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay s es (expandReturned windows s) ∧ LinkedReplay t es (expandReturned windows t) ∧ es.length ≤ 18432 := by
  obtain ⟨_, frontS, frontT, argsSP, shaSP, frontCount⟩ := expand_traceToCall_count a b pcS pcT textS textT sp src
  obtain ⟨_, hashS, hashT, digestPCs, digestPCt, digestSP, digestDst, hashCount⟩ :=
    expand_traceHash a b (frontS.keepsCode textS) (frontT.keepsCode textT) argsSP shaSP dst
  obtain ⟨_, clampS, clampT, clampCount⟩ := expandClamp_trace digestPCs digestPCt a.decoded.expandTextAfter
    b.decoded.expandTextAfter (a.decoded.tailFrame.status.trans aliveS) (b.decoded.tailFrame.status.trans aliveT)
    digestSP digestDst
  obtain ⟨_, backS, backT, backCount⟩ := expandRestore_trace a.decoded.tailFrame b.decoded.tailFrame a.decoded.tailPC b.decoded.tailPC
    (clampS.keepsCode a.decoded.expandTextAfter) (clampT.keepsCode b.decoded.expandTextAfter)
    ((expand_abi windows s a.decoded.tailFrame).status.trans aliveS) ((expand_abi windows t b.decoded.tailFrame).status.trans aliveT)
    sp lr
  exact ⟨_, ((frontS.append hashS).append clampS).append backS,
    ((frontT.append hashT).append clampT).append backT,
    by
      have finalCount : expandClamp.length + expandRestore.length ≤ 128 := by decide +kernel
      simp only [List.length_append, clampCount, backCount]
      omega⟩

set_option maxRecDepth 8192 in
theorem expand_traceToCall {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : ExpandTraceInvocation windows base s) (b : ExpandTraceInvocation windows base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (source : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ es, LinkedReplay s es (expandCallSite s) ∧ LinkedReplay t es (expandCallSite t) ∧
      (expandCallSite s).sp = (expandCallSite t).sp ∧
      (expandSHAEntry windows s).sp = (expandSHAEntry windows t).sp := by
  obtain ⟨es, a', b', stk, m, _⟩ := expand_traceToCall_count a b pcS pcT textS textT sp source
  exact ⟨es, a', b', stk, m⟩

set_option maxRecDepth 8192 in
theorem expand_linkedTracePublic {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : ExpandTraceInvocation windows base s) (b : ExpandTraceInvocation windows base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (dst : s.readReg64 .x0 = t.readReg64 .x0) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay s es (expandReturned windows s) ∧ LinkedReplay t es (expandReturned windows t) := by
  obtain ⟨es, a', b', _⟩ := expand_linkedTracePublic_count a b pcS pcT textS textT aliveS aliveT sp src dst lr
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
