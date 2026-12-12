import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore
import Proofs.Ed25519Expand.ARM64Prefix
import Proofs.Ed25519Expand.ARM64SeedCopyTrace
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.ARM64.ImportedTraceRelation

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame replay_public checkPublicFragment needsFlags)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded sp_immediate_observation_eq)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState enter_code frameEnterEvents saveCode save_code_events)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

private theorem callerEnter_tracePublic (locals : BitVec 12) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (alignedS : s.spAligned = true) (alignedT : t.spAligned = true)
    (frameS : (s.sp - 96#64) &&& 15#64 = 0#64) (frameT : (t.sp - 96#64) &&& 15#64 = 0#64)
    (writeS : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writeT : ∀ i : Fin 12, t.mem.canWrite (t.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerEnter locals) s = decodedEvents (callerEnter locals) t := by
  let left := enteredState s 96#64
  let right := enteredState t 96#64
  have top : left.sp = right.sp := congrArg (· - 96#64) sp
  have site : left.pc = right.pc := congrArg (· + 28#64) pc
  have reserve := sp_immediate_observation_eq .SUB locals false left right site top
  have frame : frameEnterEvents s.pc s.sp 96#64 = frameEnterEvents t.pc t.sp 96#64 := by rw [pc, sp]
  have savedS := save_code_events s _ alignedS frameS writeS
  have savedT := save_code_events t _ alignedT frameT writeT
  have stateS : runDecoded (saveCode 96#64) s = left := enter_code s _ alignedS frameS writeS
  have stateT : runDecoded (saveCode 96#64) t = right := enter_code t _ alignedT frameT writeT
  simp only [callerEnter, decodedEvents_append, savedS, savedT, stateS, stateT, frame, decodedEvents]
  exact congrArg (fun e => frameEnterEvents t.pc t.sp 96#64 ++ [e]) reserve

private theorem expandSaved_seedPointer (s : Arm64.State) :
    (expandSaved s).readReg64 .x0 = s.readReg64 .x0 :=
  (decoded_register_frame (· == 0) expandSave s (by decide +kernel)).regs 0 (by decide)

theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

theorem expandFragment_tracePublic_count {windows : LinkProfile} {base : Word} {s t : Arm64.State} {off : Nat}
    {code : List Arm64.Instr} {known : List (BitVec 5)}
    (checked : checkStraightLine (expandProgram windows) off code = true)
    (pub : checkPublicFragment known code = true) (flags : needsFlags code = false)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (same : PublicRegisters known s t) :
    ∃ es, LinkedReplay s es (runDecoded code s) ∧ LinkedReplay t es (runDecoded code t) ∧
      PublicRegisters known (runDecoded code s) (runDecoded code t) ∧ es.length = code.length := by
  obtain ⟨es, a⟩ := fragment_replay checked pcS textS liveS
  obtain ⟨_, b⟩ := fragment_replay checked pcT textT liveT
  have observed := replay_public a b same (by rw [flags]; intro no; contradiction) pub
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from a forms, observed.1.symm ▸ LinkedReplay.from b forms, observed.2, by rw [a.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

private theorem expandSave_tracePublic_count {windows : LinkProfile} {base : Word} {s t : Arm64.State}
    (a : SnapshotFrameGrant s) (b : SnapshotFrameGrant t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : (expandSaved s).status = .Running) (liveT : (expandSaved t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (expandSaved s) ∧ LinkedReplay t es (expandSaved t) ∧ es.length = expandSave.length := by
  have checked := (expand_decodes windows).1
  obtain ⟨es, first⟩ := fragment_replay checked
    (show s.pc = base + BitVec.ofNat 64 0 from by simpa using pcS) textS liveS
  obtain ⟨_, second⟩ := fragment_replay checked
    (show t.pc = base + BitVec.ofNat 64 0 from by simpa using pcT) textT liveT
  have same := first.decoded_events.trans ((callerEnter_tracePublic 64 (pcS.trans pcT.symm) sp
    a.aligned b.aligned a.frameAligned b.frameAligned a.write b.write).trans second.decoded_events.symm)
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from first forms, same.symm ▸ LinkedReplay.from second forms, by rw [first.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

private theorem expandHeader_tracePublic_count {windows : LinkProfile} {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 32#64) (pcT : t.pc = base + 32#64)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : (runDecoded expandDescriptorHeader s).status = .Running)
    (liveT : (runDecoded expandDescriptorHeader t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded expandDescriptorHeader s) ∧
      LinkedReplay t es (runDecoded expandDescriptorHeader t) ∧
      (runDecoded expandDescriptorHeader s).sp = (runDecoded expandDescriptorHeader t).sp ∧ es.length = expandDescriptorHeader.length := by
  have same : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  obtain ⟨es, ra, rb, next, count⟩ := expandFragment_tracePublic_count (expand_decodes windows).2.1
    (by decide +kernel) (by decide +kernel) pcS pcT textS textT liveS liveT same
  exact ⟨es, ra, rb, next.stack, count⟩

private def expandPayloadAllocation := [Arm64.Instr.addSubImm .W64 .ADD .x15 .sp 0#12 false]

private theorem expandPayload_code :
    expandDescriptorPayload = expandPayloadAllocation ++ snapshotCoordinate .x0 0 24 := rfl

private theorem expandPayloadAllocation_observations (s : Arm64.State) :
    decodedEvents expandPayloadAllocation s = [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] := rfl

private theorem expandPayload_tracePublic_count {windows : LinkProfile} {base : Word} {s t : Arm64.State}
    (a : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24)
    (b : CoordinateSnapshotGrant (expandPayloadEntry t) .x0 0 24)
    (pcS : (expandHeader s).pc = base + 56#64) (pcT : (expandHeader t).pc = base + 56#64)
    (textS : (expandProgram windows base).CodeLoaded (expandHeader s).mem)
    (textT : (expandProgram windows base).CodeLoaded (expandHeader t).mem)
    (liveS : (expandPayload s).status = .Running) (liveT : (expandPayload t).status = .Running)
    (sp : (expandHeader s).sp = (expandHeader t).sp)
    (src : (expandHeader s).readReg64 .x0 = (expandHeader t).readReg64 .x0) :
    ∃ es, LinkedReplay (expandHeader s) es (expandPayload s) ∧ LinkedReplay (expandHeader t) es (expandPayload t) ∧ es.length = expandDescriptorPayload.length := by
  have checked := (expand_decodes windows).2.2.1
  obtain ⟨es, first⟩ := fragment_replay checked pcS textS liveS
  obtain ⟨_, second⟩ := fragment_replay checked pcT textT liveT
  have pc : (expandHeader s).pc = (expandHeader t).pc := pcS.trans pcT.symm
  have workPC : (expandPayloadEntry s).pc = (expandPayloadEntry t).pc := by
    change (expandHeader s).pc + 4#64 = (expandHeader t).pc + 4#64
    rw [pc]
  have entryS := expandPayloadEntry_effect s
  have entryT := expandPayloadEntry_effect t
  have copy := snapshotCoordinate_tracePublic 0 24 a b workPC
    (entryS.1.trans (sp.trans entryT.1.symm)) (entryS.2.2.1.trans (src.trans entryT.2.2.1.symm))
    (entryS.2.1.trans (sp.trans entryT.2.1.symm))
  have share : decodedEvents expandDescriptorPayload (expandHeader s) =
      decodedEvents expandDescriptorPayload (expandHeader t) := by
    rw [expandPayload_code, decodedEvents_append, decodedEvents_append,
      expandPayloadAllocation_observations, expandPayloadAllocation_observations, pc, sp]
    exact congrArg _ copy
  have same := first.decoded_events.trans (share.trans second.decoded_events.symm)
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from first forms, same.symm ▸ LinkedReplay.from second forms, by rw [first.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

private theorem expandArgs_trace {windows : LinkProfile} {base : Word} {s t : Arm64.State}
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
    (expandHeader s).readReg64 .x0 = s.readReg64 .x0 :=
  ((decoded_register_frame (· == 0) expandDescriptorHeader (expandSaved s) (by decide +kernel)).regs 0
    (by decide)).trans (expandSaved_seedPointer s)

set_option maxRecDepth 8192 in
private theorem expand_traceToCall_count {windows : LinkProfile} {base : Word} {s t : Arm64.State}
    (a : ExpandPrefixResult windows base s) (b : ExpandPrefixResult windows base t)
    (frameS : SnapshotFrameGrant s) (frameT : SnapshotFrameGrant t)
    (payloadS : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24)
    (payloadT : CoordinateSnapshotGrant (expandPayloadEntry t) .x0 0 24)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (source : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ es, LinkedReplay s es (expandCallSite s) ∧ LinkedReplay t es (expandCallSite t) ∧
      (expandCallSite s).sp = (expandCallSite t).sp ∧
      (expandSHAEntry windows s).sp = (expandSHAEntry windows t).sp ∧ es.length ≤ 128 := by
  obtain ⟨_, saveS, saveT, saveCount⟩ := expandSave_tracePublic_count frameS frameT pcS pcT textS textT
    a.savedLive b.savedLive sp
  have savedSame := (expandSaved_sp s frameS).trans ((congrArg (· - 160#64) sp).trans (expandSaved_sp t frameT).symm)
  have savedTextS := saveS.keepsCode textS
  have savedTextT := saveT.keepsCode textT
  obtain ⟨_, headerS, headerT, headerSP, headerCount⟩ := expandHeader_tracePublic_count a.savedPC b.savedPC
    savedTextS savedTextT a.headerLive b.headerLive savedSame
  have headerSource := (expandHeader_keepsSource s).trans (source.trans (expandHeader_keepsSource t).symm)
  have headTextS := headerS.keepsCode savedTextS
  have headTextT := headerT.keepsCode savedTextT
  obtain ⟨_, copiedS, copiedT, payloadCount⟩ := expandPayload_tracePublic_count payloadS payloadT a.headerPC b.headerPC
    headTextS headTextT a.payloadLive b.payloadLive headerSP headerSource
  have payloadStack (q : Arm64.State) (g : CoordinateSnapshotGrant (expandPayloadEntry q) .x0 0 24) :
      (expandPayload q).sp = (expandHeader q).sp :=
    (expandPayload_stack q g).trans (expandPayloadEntry_effect q).1
  have payloadSP := (payloadStack s payloadS).trans (headerSP.trans (payloadStack t payloadT).symm)
  obtain ⟨_, argsS, argsT, argsSP, argsCount⟩ := expandArgs_trace a.payloadPC b.payloadPC
    (copiedS.keepsCode headTextS) (copiedT.keepsCode headTextT) a.siteLive b.siteLive payloadSP
  exact ⟨_, ((saveS.append headerS).append copiedS).append argsS,
    ((saveT.append headerT).append copiedT).append argsT, argsSP,
    (expandArgumentStack windows s).trans (payloadSP.trans (expandArgumentStack windows t).symm),
    by simp only [List.length_append, saveCount, headerCount, payloadCount, argsCount]; decide +kernel⟩

private theorem expandCall_events (windows : LinkProfile) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (expandCall windows) s = instructionObservation (expandCall windows) t := by
  cases windows <;> change
    (⟨s.pc, s.pc + _, s.sp, s.sp, []⟩ : InstructionObservation) =
    ⟨t.pc, t.pc + _, t.sp, t.sp, []⟩ <;> rw [pc, sp]

private theorem expandCall_trace {windows : LinkProfile} {base : Word} {s t : Arm64.State}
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

set_option maxRecDepth 8192 in
theorem expandPrefix_uniform {windows : LinkProfile} {base : Word} {s t : Arm64.State}
    (a : ExpandPrefixResult windows base s) (b : ExpandPrefixResult windows base t)
    (frameS : SnapshotFrameGrant s) (frameT : SnapshotFrameGrant t)
    (payloadS : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24)
    (payloadT : CoordinateSnapshotGrant (expandPayloadEntry t) .x0 0 24)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (source : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ es, LinkedReplay s es (expandSHAEntry windows s) ∧ LinkedReplay t es (expandSHAEntry windows t) ∧
      es.length ≤ 129 := by
  obtain ⟨pre, pS, pT, same, _, count⟩ := expand_traceToCall_count a b frameS frameT payloadS payloadT
    pcS pcT textS textT sp source
  obtain ⟨_, cS, cT, callCount⟩ := expandCall_trace a.sitePC b.sitePC
    (pS.keepsCode textS) (pT.keepsCode textT) a.siteLive b.siteLive same
  exact ⟨_, pS.append cS, pT.append cT, by simp only [List.length_append, callCount]; omega⟩

end Crypto.Ed25519.Expand.ARM64
