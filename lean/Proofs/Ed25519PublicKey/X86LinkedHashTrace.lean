import Proofs.Ed25519PublicKey.X86LinkedHash
import Proofs.SHA512Block.X86SeedFinalPublicTrace
import Proofs.SHA512Block.X86SeedUpdateControl

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64

theorem linkedCall {windows base authority routine decoder image address s disp}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch windows base routine v)
    (view : MachineSeedCallView decoder image address authority s (step (seedCall disp) s) disp) :
    LinkedReplay windows base authority s [(s.rip, seedCall disp, seedCallAccess s)] (step (seedCall disp) s) :=
  .step routine ((fetch s).symm.trans view.fetched) (.direct disp view.live) view.grant (.nil _)

private theorem finalObserved_linked {windows base authority s before call compress after}
    (observed : SeedFinalObserved (imageBase windows base .shaFinal) authority s before call compress after) :
    LinkedReplay windows base authority s (before ++ call ++ compress ++ after) (finalReturned s) := by
  obtain ⟨_, prep⟩ := observed.prelude
  obtain ⟨_, runBlock⟩ := observed.block
  obtain ⟨_, ret⟩ := observed.finish
  have one := LinkedReplay.fromScalar (routine := .shaFinal) (fun _ => rfl) prep
  have two := linkedCall (routine := .shaFinal) (fun _ => rfl) observed.callStep
  have three := LinkedReplay.fromScalar (routine := .shaBlocks) (fun _ => by
    rw [(wrapperOffsets windows base).2.2.2]; rfl) runBlock
  have four := LinkedReplay.fromScalar (routine := .shaFinal) (fun _ => rfl) ret
  rw [observed.callTrace]
  exact ((one.append two).append three).append four

theorem blockObservation_eq_scalar (code : List Instr) (s : Cpu) :
    blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => exact congrArg (List.cons (s.rip, i, (Crypto.BlsFpNeg.X86_64.localAccesses s i).getD [])) (ih (step i s))

theorem twoRegisterMoves_observed {s t : Cpu} (a b c d : GPR)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation [⟨.mov .q (.reg a) (.reg b), 3⟩, ⟨.mov .q (.reg c) (.reg d), 3⟩] s =
      blockObservation [⟨.mov .q (.reg a) (.reg b), 3⟩, ⟨.mov .q (.reg c) (.reg d), 3⟩] t := by
  let i : Instr := ⟨.mov .q (.reg a) (.reg b), 3⟩
  have after (u : Cpu) (live : u.ms = none) : (step i u).rip = u.rip + 3#64 := by
    simp [i, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]
  change [(s.rip, i, []), ((step i s).rip, _, [])] = [(t.rip, i, []), ((step i t).rip, _, [])]
  rw [after s ls, after t lt, pc]

private theorem observation_append (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, blockObservation, ih, List.foldl_cons, run]

private theorem wrapperSetup_observed {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation wrapperSetup s = blockObservation wrapperSetup t := by
  let save := Crypto.Poly1305.X86_64.callerEnter 216#64 7
  let finish : List Instr := [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩]
  change blockObservation (save ++ finish) s = blockObservation (save ++ finish) t
  have saved : blockObservation save s = blockObservation save t := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 216 7 pc sp ls lt
  have ready (u : Cpu) (live : u.ms = none) :
      (run save u).rip = u.rip + 17#64 ∧ (run save u).ms = none := by
    rw [show run save u = _ from Crypto.Poly1305.X86_64.caller_enter_execution u 216#64 7 live]
    have state := Crypto.Poly1305.X86_64.entered_caller_state u 216#64 7
    exact ⟨state.2.1, state.1.trans live⟩
  have rs := ready s ls
  have rt := ready t lt
  have line := rs.1.trans ((congrArg (· + 17#64) pc).trans rt.1.symm)
  have after (u : Cpu) (live : u.ms = none) :
      blockObservation finish u = [(u.rip, finish[0]!, []), (u.rip + 3#64, finish[1]!, []),
        (u.rip + 6#64, finish[2]!, [])] := by
    simp [finish, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, BitVec.add_assoc]
  rw [observation_append, observation_append, saved, after _ rs.2, after _ rt.2, line]

private theorem wrapperRestore_observed {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation wrapperRestore s = blockObservation wrapperRestore t := by
  let zero : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩
  have view (u : Cpu) (live : u.ms = none) : (step zero u).rip = u.rip + 5#64 ∧
      (step zero u).regs.get .rsp = u.regs.get .rsp ∧ (step zero u).ms = none := by
    simp [zero, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  have vs := view s ls
  have vt := view t lt
  change (_, zero, []) :: blockObservation _ (step zero s) = (_, zero, []) :: blockObservation _ (step zero t)
  rw [blockObservation_eq_scalar, blockObservation_eq_scalar, pc]
  congr 1
  exact callerReturn_tracePublic 216 7 (vs.1.trans ((congrArg (· + 5#64) pc).trans vt.1.symm))
    (vs.2.1.trans (sp.trans vt.2.1.symm)) vs.2.2 vt.2.2

structure SeedWrapperPublicMatch (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  initSiteSP : (wrapperInitSite s).regs.get .rsp = (wrapperInitSite t).regs.get .rsp
  initPC : (wrapperInitEntry s).rip = (wrapperInitEntry t).rip
  initDest : (wrapperInitEntry s).regs.get .rdi = (wrapperInitEntry t).regs.get .rdi
  initSP : (wrapperInitEntry s).regs.get .rsp = (wrapperInitEntry t).regs.get .rsp
  updateArgsPC : (wrapperInitialized s).rip = (wrapperInitialized t).rip
  updateSiteSP : (wrapperUpdateSite s).regs.get .rsp = (wrapperUpdateSite t).regs.get .rsp
  updatePC : (wrapperUpdateEntry s).rip = (wrapperUpdateEntry t).rip
  updateSP : (wrapperUpdateEntry s).regs.get .rsp = (wrapperUpdateEntry t).regs.get .rsp
  updateState : (wrapperUpdateEntry s).regs.get .rdi = (wrapperUpdateEntry t).regs.get .rdi
  updateDescriptor : (wrapperUpdateEntry s).regs.get .rsi = (wrapperUpdateEntry t).regs.get .rsi
  updateOffset : updateOffsetWord (updateSaved (wrapperUpdateEntry s)) = updateOffsetWord (updateSaved (wrapperUpdateEntry t))
  updateDataS : SeedUpdateData (wrapperUpdateEntry s)
  updateDataT : SeedUpdateData (wrapperUpdateEntry t)
  finalArgsPC : (wrapperUpdated s).rip = (wrapperUpdated t).rip
  finalSiteSP : (wrapperFinalSite s).regs.get .rsp = (wrapperFinalSite t).regs.get .rsp
  final : SeedFinalPublicMatch (wrapperFinalEntry s) (wrapperFinalEntry t)
  retPC : (wrapperFinalized s).rip = (wrapperFinalized t).rip
  retSP : (wrapperFinalized s).regs.get .rsp = (wrapperFinalized t).regs.get .rsp

private theorem access_live {base auth s i tail} (p : WrapperAccess base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

private theorem wrapperCall_matched {windows base a b s t off disp}
    (ps : SeedCallPlacement wrapperImage (imageBase windows base .sha512) a s off disp)
    (pt : SeedCallPlacement wrapperImage (imageBase windows base .sha512) b t off disp)
    (fits : off < 2 ^ 64) (decodes : Crypto.X86_64.FieldReplay.decodeAt seedDecode wrapperImage off = some (seedCall disp))
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, LinkedReplay windows base a s events (step (seedCall disp) s) ∧
      LinkedReplay windows base b t events (step (seedCall disp) t) ∧ events.length = 1 := by
  have cs := seedCall_replays wrapperImage _ a s off disp fits decodes ps
  have ct := seedCall_replays wrapperImage _ b t off disp fits decodes pt
  have same : (s.rip, seedCall disp, seedCallAccess s) = (t.rip, seedCall disp, seedCallAccess t) := by
    simp only [seedCallAccess, ps.site, pt.site, sp]
  exact ⟨_, linkedCall (routine := .sha512) (fun _ => rfl) cs,
    (by
      change LinkedReplay windows base b t [(s.rip, seedCall disp, seedCallAccess s)] (step (seedCall disp) t)
      rw [same]
      exact linkedCall (routine := .sha512) (fun _ => rfl) ct), rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem seedWrapper_linkedTracePublic_count {windows base a b s t}
    (ps : SeedWrapperPlacement (imageBase windows base .sha512) a s)
    (pt : SeedWrapperPlacement (imageBase windows base .sha512) b t)
    (same : SeedWrapperPublicMatch s t) :
    ∃ events, LinkedReplay windows base a s events (wrapperReturned s) ∧
      LinkedReplay windows base b t events (wrapperReturned t) ∧ events.length ≤ 13000 := by
  have offsets := wrapperOffsets windows base
  have setup := wrapperSetup_observed (access_live ps.setup) (access_live pt.setup) same.pc same.sp
  obtain ⟨_, setupS, setupT⟩ := seedReplay_matched ps.setup pt.setup setup
  obtain ⟨_, callInitS, callInitT, callInitCount⟩ := wrapperCall_matched ps.callInit pt.callInit (by decide) wrapper_calls.1 same.initSiteSP
  obtain ⟨es, initS⟩ := (seedWrapper_replays _ _ _ ps).init
  obtain ⟨et, initT⟩ := (seedWrapper_replays _ _ _ pt).init
  have initS' : Crypto.Poly1305.X86_64.Replay Crypto.SHA512.X86Code (imageBase windows base .sha512 + 80#64) a
      (wrapperInitEntry s) Crypto.SHA512.x86Ops es (wrapperInitialized s) := by rw [← wrapperPaths_decode.1]; exact initS
  have initT' : Crypto.Poly1305.X86_64.Replay Crypto.SHA512.X86Code (imageBase windows base .sha512 + 80#64) b
      (wrapperInitEntry t) Crypto.SHA512.x86Ops et (wrapperInitialized t) := by rw [← wrapperPaths_decode.1]; exact initT
  have initEvents := Crypto.SHA512.X86_64.trace initS' initT' same.initPC same.initDest same.initSP
  have nativeInitS := LinkedReplay.fromMultiply (routine := .shaInit) (fun _ => by rw [offsets.1]; rfl) initS
  have nativeInitT : LinkedReplay windows base b (wrapperInitEntry t) es (wrapperInitialized t) :=
    initEvents.symm ▸ LinkedReplay.fromMultiply (routine := .shaInit) (fun _ => by rw [offsets.1]; rfl) initT
  have prepUpdate : blockObservation updateArgs (wrapperInitialized s) = blockObservation updateArgs (wrapperInitialized t) :=
    twoRegisterMoves_observed _ _ _ _ (access_live ps.prepareUpdate) (access_live pt.prepareUpdate) same.updateArgsPC
  obtain ⟨_, prepUpdateS, prepUpdateT⟩ := seedReplay_matched ps.prepareUpdate pt.prepareUpdate prepUpdate
  obtain ⟨_, callUpdateS, callUpdateT, callUpdateCount⟩ := wrapperCall_matched ps.callUpdate pt.callUpdate (by decide)
    wrapper_calls.2.1 same.updateSiteSP
  obtain ⟨_, _, updateS, updateT, updateCount⟩ := seedUpdate_linkedReplayPublicFromMetadata_count ps.update pt.update
    same.updateDataS same.updateDataT same.updatePC same.updateSP same.updateState same.updateDescriptor same.updateOffset
  have prepFinal : blockObservation finalArgs (wrapperUpdated s) = blockObservation finalArgs (wrapperUpdated t) :=
    twoRegisterMoves_observed _ _ _ _ (access_live ps.prepareFinal) (access_live pt.prepareFinal) same.finalArgsPC
  obtain ⟨_, prepFinalS, prepFinalT⟩ := seedReplay_matched ps.prepareFinal pt.prepareFinal prepFinal
  obtain ⟨_, callFinalS, callFinalT, callFinalCount⟩ := wrapperCall_matched ps.callFinal pt.callFinal (by decide)
    wrapper_calls.2.2.1 same.finalSiteSP
  have finalPlaceS : SeedFinalPlacement (imageBase windows base .shaFinal) a (wrapperFinalEntry s) :=
    offsets.2.2.1 ▸ ps.finalize
  have finalPlaceT : SeedFinalPlacement (imageBase windows base .shaFinal) b (wrapperFinalEntry t) :=
    offsets.2.2.1 ▸ pt.finalize
  obtain ⟨_, _, _, _, finalS, finalT, finalCount⟩ := seedFinal_linkedReplayPublic_count finalPlaceS finalPlaceT same.final
  obtain ⟨_, retS, retT⟩ := seedReplay_matched ps.ret pt.ret (wrapperRestore_observed
    (access_live ps.ret) (access_live pt.ret) same.retPC same.retSP)
  have attach {auth start out code es} (p : MachineSeedReplay seedDecode wrapperImage
      (imageBase windows base .sha512) auth start code es out) : LinkedReplay windows base auth start es out :=
    LinkedReplay.fromScalar (routine := .sha512) (fun _ => rfl) p
  have updateLinked {auth start out code es} (p : MachineSeedReplay seedDecode updateImage
      (imageBase windows base .sha512 + 176#64) auth start code es out) : LinkedReplay windows base auth start es out :=
    LinkedReplay.fromScalar (routine := .shaUpdate) (fun _ => by rw [offsets.2.1]; rfl) p
  refine ⟨_, ((((((((attach setupS).append callInitS).append nativeInitS).append (attach prepUpdateS)).append
    callUpdateS).append (updateLinked updateS)).append (attach prepFinalS)).append callFinalS).append
    ((finalObserved_linked finalS).append (attach retS)),
    ((((((((attach setupT).append callInitT).append nativeInitT).append (attach prepUpdateT)).append
    callUpdateT).append (updateLinked updateT)).append (attach prepFinalT)).append callFinalT).append
    ((finalObserved_linked finalT).append (attach retT)), ?_⟩
  simp only [List.length_append] at finalCount
  have localCount : wrapperSetup.length + Crypto.SHA512.x86Ops.length + updateArgs.length +
      finalArgs.length + wrapperRestore.length ≤ 128 := by decide +kernel
  simp only [List.length_append, setupS.event_count, initS.event_count, prepUpdateS.event_count,
    prepFinalS.event_count, retS.event_count]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem seedWrapper_linkedTracePublic {windows base a b s t}
    (ps : SeedWrapperPlacement (imageBase windows base .sha512) a s)
    (pt : SeedWrapperPlacement (imageBase windows base .sha512) b t)
    (same : SeedWrapperPublicMatch s t) :
    ∃ events, LinkedReplay windows base a s events (wrapperReturned s) ∧
      LinkedReplay windows base b t events (wrapperReturned t) := by
  obtain ⟨events, a', b', _⟩ := seedWrapper_linkedTracePublic_count ps pt same
  exact ⟨events, a', b'⟩

end Crypto.Ed25519.PublicKey.X86_64
