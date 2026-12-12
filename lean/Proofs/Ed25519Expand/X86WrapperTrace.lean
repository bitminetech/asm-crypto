import Proofs.Ed25519Expand.X86Trace
import Proofs.Ed25519Expand.X86SuffixAdmission
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerEnter_tracePublic callerReturn_tracePublic clamp_effect)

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

private theorem access_live {windows base auth s i tail} (p : ExpandAccess windows base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem prefix_matched {windows base authA authB s t}
    (ps : ExpandPrefixPlacement windows base authA s)
    (pt : ExpandPrefixPlacement windows base authB t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (src : s.regs.get .rdi = t.regs.get .rdi) (ls : s.ms = none) (lt : t.ms = none) :
    ∃ events, Replay windows base authA s events (expandSHAEntry windows s) ∧
      Replay windows base authB t events (expandSHAEntry windows t) ∧ events.length ≤ 22 := by
  have sView := expandPrefix_control s ls
  have tView := expandPrefix_control t lt
  have headerPC := sView.savedPC.trans ((congrArg (fun p : Val => p + 14#64) pc).trans tView.savedPC.symm)
  have headerSP := sView.savedStack.trans ((congrArg (fun p : Val => p - 120#64) sp).trans tView.savedStack.symm)
  have copyPC := sView.headerPC.trans ((congrArg (fun p : Val => p + 43#64) pc).trans tView.headerPC.symm)
  have copySP := sView.headerStack.trans ((congrArg (fun p : Val => p - 120#64) sp).trans tView.headerStack.symm)
  have seed := sView.headerSource.trans (src.trans tView.headerSource.symm)
  have argsPC := sView.payloadPC.trans ((congrArg (fun p : Val => p + 78#64) pc).trans tView.payloadPC.symm)
  have callSP := sView.readyStack.trans ((congrArg (fun p : Val => p - 120#64) sp).trans tView.readyStack.symm)
  have entry : blockObservation expandSave s = blockObservation expandSave t := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 72 4 pc sp (ls) (lt)
  obtain ⟨_, saveS, saveT⟩ := seedReplay_matched ps.save pt.save entry
  have headObs : blockObservation expandDescriptorHeader (expandSaved s) = blockObservation expandDescriptorHeader (expandSaved t) := by
    rw [expandHeader_observed _ ((access_live ps.header)), expandHeader_observed _ ((access_live pt.header)),
      headerPC, headerSP]
  obtain ⟨_, headS, headT⟩ := seedReplay_matched ps.header pt.header headObs
  have copyObs : blockObservation expandDescriptorPayload (expandHeader s) = blockObservation expandDescriptorPayload (expandHeader t) := by
    rw [expandPayload_observed _ ((access_live ps.payload)), expandPayload_observed _ ((access_live pt.payload)),
      copyPC, copySP, seed]
  obtain ⟨_, copyS, copyT⟩ := seedReplay_matched ps.payload pt.payload copyObs
  have argsObs : blockObservation expandHashArgs (expandPayload s) = blockObservation expandHashArgs (expandPayload t) :=
    twoRegisterMoves_observed _ _ _ _ ((access_live ps.args)) ((access_live pt.args)) argsPC
  obtain ⟨_, argsS, argsT⟩ := seedReplay_matched ps.args pt.args argsObs
  have call {auth : Authority} (u : Cpu) (place : ExpandPrefixPlacement windows base auth u) :
      Replay windows base auth (expandCallSite u)
        [((expandCallSite u).rip, expandCall windows, seedCallAccess (expandCallSite u))]
        (expandSHAEntry windows u) := by
    have linked := machineSeedCall_replays expandDecode (expandImage windows) base
      auth (expandCallSite u) 84 (hashOffset windows - 89#64) (by decide) (expand_decodes windows).2.2.2.2.1 place.call
    exact .step none linked.fetched (.direct _ linked.live) linked.grant (.nil _)
  have sameCall : ([( (expandCallSite s).rip, expandCall windows, seedCallAccess (expandCallSite s))] : List Event) =
      [((expandCallSite t).rip, expandCall windows, seedCallAccess (expandCallSite t))] := by
    simp only [ps.call.site, pt.call.site, seedCallAccess, callSP]
  have callT : Replay windows base authB (expandCallSite t)
      [((expandCallSite s).rip, expandCall windows, seedCallAccess (expandCallSite s))] (expandSHAEntry windows t) :=
    sameCall.symm ▸ call t pt

  have beforeS := (((Replay.fromLocal saveS).append (Replay.fromLocal headS)).append (Replay.fromLocal copyS)).append (Replay.fromLocal argsS)
  have beforeT := (((Replay.fromLocal saveT).append (Replay.fromLocal headT)).append (Replay.fromLocal copyT)).append (Replay.fromLocal argsT)
  refine ⟨_, beforeS.append (call s ps), beforeT.append callT, ?_⟩
  have count : expandSave.length + expandDescriptorHeader.length + expandDescriptorPayload.length +
    expandHashArgs.length + 1 ≤ 22 := by decide +kernel
  simpa only [List.length_append, List.length_cons, List.length_nil, saveS.event_count, headS.event_count,
    copyS.event_count, argsS.event_count] using count

set_option maxRecDepth 8192 in
theorem suffix_matched {windows base authA authB s t}
    (clampS : ExpandAccess windows base authA s expandClamp)
    (clampT : ExpandAccess windows base authB t expandClamp)
    (restoreS : ExpandAccess windows base authA (run expandClamp s) expandRestore)
    (restoreT : ExpandAccess windows base authB (run expandClamp t) expandRestore)
    (pc : s.rip = t.rip) (dst : s.regs.get .rbx = t.regs.get .rbx)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (returnPC : (run expandClamp s).rip = (run expandClamp t).rip) :
    ∃ events, Replay windows base authA s events (run expandRestore (run expandClamp s)) ∧
      Replay windows base authB t events (run expandRestore (run expandClamp t)) ∧ events.length ≤ 11 := by
  have clampObs : blockObservation expandClamp s = blockObservation expandClamp t := by
    rw [clamp_observed _ (access_live clampS), clamp_observed _ (access_live clampT), pc, dst]
  obtain ⟨_, pruneS, pruneT⟩ := seedReplay_matched clampS clampT clampObs
  have stackS := (clamp_effect s (access_live clampS)).stack
  have stackT := (clamp_effect t (access_live clampT)).stack
  have retObs : blockObservation expandRestore (run expandClamp s) =
      blockObservation expandRestore (run expandClamp t) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerReturn_tracePublic 72 4 returnPC (stackS.trans (sp.trans stackT.symm))
      (access_live restoreS) (access_live restoreT)
  obtain ⟨_, retS, retT⟩ := seedReplay_matched restoreS restoreT retObs
  refine ⟨_, (Replay.fromLocal pruneS).append (Replay.fromLocal retS),
    (Replay.fromLocal pruneT).append (Replay.fromLocal retT), ?_⟩
  simpa only [List.length_append, pruneS.event_count, retS.event_count] using
    (show expandClamp.length + expandRestore.length ≤ 11 by decide +kernel)

end Crypto.Ed25519.Expand.X86_64
