import Proofs.Ed25519PublicKey.X86ReboundExpandTail

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64

private theorem fromExpandTrace {windows base auth state out code events}
    (p : MachineSeedReplay expandDecode (expandImage windows) (imageBase windows base .expand) auth state code events out) :
    Replay windows base auth state events out := by
  induction p with
  | nil => exact .nil _
  | step live loaded form accesses grant rest ih => exact .step .expand loaded (.scalar live form accesses) grant ih

private theorem access_live {windows base auth s i tail} (p : ExpandAccess windows base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem reboundBeforeSHA_matched {windows base auth s t}
    (ps : ExpandPrefixPlacement windows (imageBase windows base .expand) auth s)
    (pt : ExpandPrefixPlacement windows (imageBase windows base .expand) auth t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (src : s.regs.get .rsi = t.regs.get .rsi) (ls : s.ms = none) (lt : t.ms = none) :
    ∃ events, Replay windows base auth s events (expandSHAEntry windows s) ∧
      Replay windows base auth t events (expandSHAEntry windows t) ∧ events.length ≤ 128 := by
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
  have call (u : Cpu) (place : ExpandPrefixPlacement windows (imageBase windows base .expand) auth u) :
      Replay windows base auth (expandCallSite u)
        [((expandCallSite u).rip, expandCall windows, seedCallAccess (expandCallSite u))]
        (expandSHAEntry windows u) := by
    have linked := machineSeedCall_replays expandDecode (expandImage windows) (imageBase windows base .expand)
      auth (expandCallSite u) 84 (hashOffset windows - 89#64) (by decide) (expand_decodes windows).2.2.2.2.1 place.call
    exact .step .expand linked.fetched (.direct _ linked.live) linked.grant (.nil _)
  have sameCall : ([( (expandCallSite s).rip, expandCall windows, seedCallAccess (expandCallSite s))] : List Event) =
      [((expandCallSite t).rip, expandCall windows, seedCallAccess (expandCallSite t))] := by
    simp only [ps.call.site, pt.call.site, seedCallAccess, callSP]
  have callT : Replay windows base auth (expandCallSite t)
      [((expandCallSite s).rip, expandCall windows, seedCallAccess (expandCallSite s))] (expandSHAEntry windows t) :=
    sameCall.symm ▸ call t pt

  have beforeS := (((fromExpandTrace saveS).append (fromExpandTrace headS)).append (fromExpandTrace copyS)).append (fromExpandTrace argsS)
  have beforeT := (((fromExpandTrace saveT).append (fromExpandTrace headT)).append (fromExpandTrace copyT)).append (fromExpandTrace argsT)
  refine ⟨_, beforeS.append (call s ps), beforeT.append callT, ?_⟩
  have count : expandSave.length + expandDescriptorHeader.length + expandDescriptorPayload.length +
    expandHashArgs.length + 1 ≤ 128 := by decide +kernel
  simpa only [List.length_append, List.length_cons, List.length_nil, saveS.event_count, headS.event_count,
    copyS.event_count, argsS.event_count] using count

set_option maxRecDepth 8192 in
theorem reboundAfterSHA_matched {windows base auth s t beforeS beforeT seedS seedT returnS returnT}
    (left : ExpandSuffixResult windows base auth s seedS beforeS returnS)
    (right : ExpandSuffixResult windows base auth t seedT beforeT returnT)
    (pc : s.rip = t.rip) (dst : s.regs.get .rbx = t.regs.get .rbx) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, Replay windows base auth s events (run expandRestore (run expandClamp s)) ∧
      Replay windows base auth t events (run expandRestore (run expandClamp t)) ∧ events.length ≤ 128 := by
  obtain ⟨clampS⟩ := left.clamp
  obtain ⟨clampT⟩ := right.clamp
  obtain ⟨returnS⟩ := left.restore
  obtain ⟨returnT⟩ := right.restore
  have clampObs : blockObservation expandClamp s = blockObservation expandClamp t := by
    rw [clamp_observed _ (access_live clampS), clamp_observed _ (access_live clampT), pc, dst]
  obtain ⟨_, pruneS, pruneT⟩ := seedReplay_matched clampS clampT clampObs
  have retObs : blockObservation expandRestore (run expandClamp s) =
      blockObservation expandRestore (run expandClamp t) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerReturn_tracePublic 72 4 (left.restorePC.trans right.restorePC.symm)
      (left.restoreSP.trans (sp.trans right.restoreSP.symm)) (access_live returnS) (access_live returnT)
  obtain ⟨_, retS, retT⟩ := seedReplay_matched returnS returnT retObs
  refine ⟨_, (fromExpandTrace pruneS).append (fromExpandTrace retS),
    (fromExpandTrace pruneT).append (fromExpandTrace retT), ?_⟩
  simpa only [List.length_append, pruneS.event_count, retS.event_count] using
    (show expandClamp.length + expandRestore.length ≤ 128 by decide +kernel)

end Crypto.Ed25519.PublicKey.X86_64.Rebound
