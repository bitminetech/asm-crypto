import Proofs.Ed25519Expand.ARM64Tail

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.ARM64 (ClampAccess clampOutput clampLow_effect clampHigh_effect clampLowered clampHighCode LinkedReplay)
open Crypto.ARM64.Imported (instructionObservation runDecoded sp_immediate_observation_eq)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents restoreCode restore_code_events)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals release_locals fragment_replay checkStraightLine_permitted)

private theorem callerLeave_tracePublic (locals : BitVec 12) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (alignedS : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (alignedT : ((t.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (readS : ∀ i : Fin 12,
      s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readT : ∀ i : Fin 12,
      t.mem.canRead (t.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (returnAddress : s.mem.read64 (s.sp + locals.zeroExtend 64 + 8#64) =
      t.mem.read64 (t.sp + locals.zeroExtend 64 + 8#64)) :
    decodedEvents (callerLeave locals) s = decodedEvents (callerLeave locals) t := by
  let releasedS := releaseLocals s locals
  let releasedT := releaseLocals t locals
  have first := sp_immediate_observation_eq .ADD locals false s t pc sp
  have lastPc : releasedS.pc = releasedT.pc := congrArg (· + 4#64) pc
  have lastSp : releasedS.sp = releasedT.sp := congrArg (· + locals.zeroExtend 64) sp
  have retS : decodedEvents (restoreCode 96#64) releasedS =
      frameReturnEvents releasedS.pc releasedS.sp 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)) :=
    restore_code_events releasedS 96#64 alignedS readS
  have retT : decodedEvents (restoreCode 96#64) releasedT =
      frameReturnEvents releasedT.pc releasedT.sp 96#64 (releasedT.mem.read64 (releasedT.sp + 8#64)) :=
    restore_code_events releasedT 96#64 alignedT readT
  have eventTails : frameReturnEvents releasedS.pc releasedS.sp 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)) =
      frameReturnEvents releasedT.pc releasedT.sp 96#64 (releasedT.mem.read64 (releasedT.sp + 8#64)) := by
    have sameLR : releasedS.mem.read64 (releasedS.sp + 8#64) = releasedT.mem.read64 (releasedT.sp + 8#64) :=
      returnAddress
    exact congrArg₂ (fun here top => frameReturnEvents here top 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)))
      lastPc lastSp |>.trans (congrArg (frameReturnEvents releasedT.pc releasedT.sp 96#64) sameLR)
  have rest : decodedEvents (restoreCode 96#64) releasedS = decodedEvents (restoreCode 96#64) releasedT :=
    retS.trans (eventTails.trans retT.symm)
  change instructionObservation (.addSubImm .W64 .ADD .sp .sp locals false) s ::
      decodedEvents (restoreCode 96#64) (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) s) =
    instructionObservation (.addSubImm .W64 .ADD .sp .sp locals false) t ::
      decodedEvents (restoreCode 96#64) (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) t)
  rw [show Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) s = releasedS from release_locals s locals,
    show Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) t = releasedT from release_locals t locals]
  exact congrArg₂ List.cons first rest

private theorem expandClamp_trace {windows : LinkProfile} {base : Word} {s t : Arm64.State}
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

private theorem expandRestore_trace {windows : LinkProfile} {base : Word} {s t u v : Arm64.State}
    (a : ExpandRestoreGrant s u) (b : ExpandRestoreGrant t v)
    (stackS : u.sp = s.sp - 96#64 - 64#64) (stackT : v.sp = t.sp - 96#64 - 64#64)
    (pcS : u.pc = base + 124#64) (pcT : v.pc = base + 124#64)
    (textS : (expandProgram windows base).CodeLoaded u.mem) (textT : (expandProgram windows base).CodeLoaded v.mem)
    (liveS : (runDecoded expandRestore u).status = .Running)
    (liveT : (runDecoded expandRestore v).status = .Running)
    (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay u es (runDecoded expandRestore u) ∧ LinkedReplay v es (runDecoded expandRestore v) ∧ es.length = expandRestore.length := by
  have restore {x y : Arm64.State} (h : y.sp = x.sp - 96#64 - 64#64) : y.sp + 64#64 = x.sp - 96#64 := by
    rw [h, BitVec.sub_add_cancel]
  have sameSP := stackS.trans ((congrArg (fun p => p - 96#64 - 64#64) sp).trans stackT.symm)
  have linkS : u.mem.read64 (u.sp + 64#64 + 8#64) = s.readReg64 .lr := by
    rw [restore stackS]
    exact a.words ⟨1, by decide⟩
  have linkT : v.mem.read64 (v.sp + 64#64 + 8#64) = t.readReg64 .lr := by
    rw [restore stackT]
    exact b.words ⟨1, by decide⟩
  have same : decodedEvents expandRestore u = decodedEvents expandRestore v := by
    apply callerLeave_tracePublic 64 (pcS.trans pcT.symm) sameSP
    · change ((u.sp + 64#64) &&& 15#64 == 0#64) = true
      rw [restore stackS]
      exact beq_iff_eq.mpr a.aligned
    · change ((v.sp + 64#64) &&& 15#64 == 0#64) = true
      rw [restore stackT]
      exact beq_iff_eq.mpr b.aligned
    · intro i
      change u.mem.canRead (u.sp + 64#64 + _) 8 = true
      rw [restore stackS]
      exact a.read i
    · intro i
      change v.mem.canRead (v.sp + 64#64 + _) 8 = true
      rw [restore stackT]
      exact b.read i
    · exact linkS.trans (lr.trans linkT.symm)
  have checked := (expand_decodes windows).2.2.2.2.2.2
  obtain ⟨es, first⟩ := fragment_replay checked pcS textS liveS
  obtain ⟨_, second⟩ := fragment_replay checked pcT textT liveT
  have obs := first.decoded_events.trans (same.trans second.decoded_events.symm)
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from first forms, obs.symm ▸ LinkedReplay.from second forms,
    by rw [first.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

private structure TailControl (base : Word) (s digest : Arm64.State) : Prop where
  pc : digest.pc = base + 96#64
  readyPC : (runDecoded expandClamp digest).pc = base + 124#64
  readyLive : (runDecoded expandClamp digest).status = .Running
  readyStack : (runDecoded expandClamp digest).sp = s.sp - 96#64 - 64#64
  output : clampOutput digest = s.readReg64 .x1

private theorem tailControl {windows : LinkProfile} {base : Word} {s digest : Arm64.State} {seed : Vector UInt8 32}
    (opening : ExpandPrefixResult windows base s) (hash : ExpandHashResult windows s digest seed)
    (prune : ClampAccess digest) : TailControl base s digest := by
  have pc := hash.abi.returnPC.trans (expandCall_effect windows base (expandCallSite s) opening.sitePC).link
  have lo := clampLow_effect digest prune.low
  have hi := clampHigh_effect (clampLowered digest) prune.high
  have cursor : (runDecoded expandClamp digest).pc = base + 124#64 := by
    change (runDecoded clampHighCode (clampLowered digest)).pc = _
    rw [hi.pc, lo.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact ⟨pc, cursor, hi.status.trans (lo.status.trans hash.abi.live),
    hi.stack.trans (lo.stack.trans (hash.abi.stack.trans
      (opening.stack.trans (by rw [BitVec.sub_sub]; rfl)))),
    (hash.abi.saved ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2⟩

set_option maxRecDepth 8192 in
theorem expandTail_uniform {windows : LinkProfile} {base : Word} {s t u v : Arm64.State}
    {seedS seedT : Vector UInt8 32}
    (prefixS : ExpandPrefixResult windows base s) (prefixT : ExpandPrefixResult windows base t)
    (a : ExpandHashResult windows s u seedS) (b : ExpandHashResult windows t v seedT)
    (pruneS : ClampAccess u) (pruneT : ClampAccess v)
    (restoreS : ExpandRestoreGrant s (runDecoded expandClamp u))
    (restoreT : ExpandRestoreGrant t (runDecoded expandClamp v))
    (textS : (expandProgram windows base).CodeLoaded u.mem) (textT : (expandProgram windows base).CodeLoaded v.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay u es (runDecoded expandRestore (runDecoded expandClamp u)) ∧
      LinkedReplay v es (runDecoded expandRestore (runDecoded expandClamp v)) ∧ es.length ≤ 64 := by
  have left := tailControl prefixS a pruneS
  have right := tailControl prefixT b pruneT
  have sharedSP := a.abi.stack.trans (prefixS.stack.trans
    ((congrArg (· - 160#64) sp).trans (prefixT.stack.symm.trans b.abi.stack.symm)))
  obtain ⟨_, lo, hi, n⟩ := expandClamp_trace left.pc right.pc textS textT left.readyLive right.readyLive
    sharedSP (left.output.trans (dst.trans right.output.symm))
  have resultS := expand_finishRebound prefixS a liveS textS pruneS restoreS
  have resultT := expand_finishRebound prefixT b liveT textT pruneT restoreT
  obtain ⟨_, doneS, doneT, m⟩ := expandRestore_trace restoreS restoreT left.readyStack right.readyStack
    left.readyPC right.readyPC (lo.keepsCode textS) (hi.keepsCode textT) resultS.live resultT.live sp lr
  exact ⟨_, lo.append doneS, hi.append doneT, by
    simp only [List.length_append, n, m]
    decide +kernel⟩

end Crypto.Ed25519.Expand.ARM64
