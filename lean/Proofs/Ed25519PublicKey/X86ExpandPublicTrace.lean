import Proofs.Ed25519PublicKey.X86LinkedHashTrace
import Proofs.Ed25519PublicKey.X86ExpandObservations
import Proofs.Ed25519PublicKey.X86SharedRegisterTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64
open Crypto.BlsFpNeg.X86_64 (localAccesses)

private theorem access_live {windows base auth s i tail} (p : ExpandAccess windows base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

structure ExpandPublicMatch (windows : Bool) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  headerPC : (expandSaved s).rip = (expandSaved t).rip
  headerSP : (expandSaved s).regs.get .rsp = (expandSaved t).regs.get .rsp
  copyPC : (expandHeader s).rip = (expandHeader t).rip
  copySP : (expandHeader s).regs.get .rsp = (expandHeader t).regs.get .rsp
  seed : (expandHeader s).regs.get .rsi = (expandHeader t).regs.get .rsi
  argsPC : (expandPayload s).rip = (expandPayload t).rip
  callSP : (expandCallSite s).regs.get .rsp = (expandCallSite t).regs.get .rsp
  hash : SeedWrapperPublicMatch (expandSHAEntry windows s) (expandSHAEntry windows t)
  clampPC : (expandDigest windows s).rip = (expandDigest windows t).rip
  clampDest : (expandDigest windows s).regs.get .rbx = (expandDigest windows t).regs.get .rbx
  retPC : (expandClamped windows s).rip = (expandClamped windows t).rip
  retSP : (expandClamped windows s).regs.get .rsp = (expandClamped windows t).regs.get .rsp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem expand_linkedTracePublic_count {windows base a b s t}
    (ps : ExpandPlacement windows (imageBase windows base .expand) a s)
    (pt : ExpandPlacement windows (imageBase windows base .expand) b t)
    (same : ExpandPublicMatch windows s t) :
    ∃ events, LinkedReplay windows base a s events (expandReturned windows s) ∧
      LinkedReplay windows base b t events (expandReturned windows t) ∧ events.length ≤ 13128 := by
  have entry : blockObservation expandSave s = blockObservation expandSave t := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 72 4 same.pc same.sp (access_live ps.save) (access_live pt.save)
  obtain ⟨_, saveS, saveT⟩ := seedReplay_matched ps.save pt.save entry
  have headObs : blockObservation expandDescriptorHeader (expandSaved s) = blockObservation expandDescriptorHeader (expandSaved t) := by
    rw [expandHeader_observed _ (access_live ps.header), expandHeader_observed _ (access_live pt.header),
      same.headerPC, same.headerSP]
  obtain ⟨_, headS, headT⟩ := seedReplay_matched ps.header pt.header headObs
  have copyObs : blockObservation expandDescriptorPayload (expandHeader s) = blockObservation expandDescriptorPayload (expandHeader t) := by
    rw [expandPayload_observed _ (access_live ps.payload), expandPayload_observed _ (access_live pt.payload),
      same.copyPC, same.copySP, same.seed]
  obtain ⟨_, copyS, copyT⟩ := seedReplay_matched ps.payload pt.payload copyObs
  have argsObs : blockObservation expandHashArgs (expandPayload s) = blockObservation expandHashArgs (expandPayload t) :=
    twoRegisterMoves_observed _ _ _ _ (access_live ps.arguments) (access_live pt.arguments) same.argsPC
  obtain ⟨_, argsS, argsT⟩ := seedReplay_matched ps.arguments pt.arguments argsObs
  have call (auth : Authority) (u : Cpu) (place : ExpandPlacement windows (imageBase windows base .expand) auth u) :=
    linkedCall (routine := .expand) (fun _ => rfl)
      (machineSeedCall_replays expandDecode (expandImage windows) (imageBase windows base .expand) auth (expandCallSite u) 84
        (hashOffset windows - 89#64) (by decide) (expand_decodes windows).2.2.2.2.1 place.hashCall)
  have sameCall : ([( (expandCallSite s).rip, expandCall windows, seedCallAccess (expandCallSite s))] : List Event) =
      [((expandCallSite t).rip, expandCall windows, seedCallAccess (expandCallSite t))] := by
    simp only [ps.hashCall.site, pt.hashCall.site, seedCallAccess, same.callSP]
  have callT : LinkedReplay windows base b (expandCallSite t)
      [((expandCallSite s).rip, expandCall windows, seedCallAccess (expandCallSite s))] (expandSHAEntry windows t) :=
    sameCall.symm ▸ call b t pt
  have shaBase : imageBase windows base .expand + hashOffset windows = imageBase windows base .sha512 := by
    rw [← (expandOffsets windows base).1]
    exact (expandOffsets windows base).2
  have wrapperS : SeedWrapperPlacement (imageBase windows base .sha512) a (expandSHAEntry windows s) :=
    shaBase ▸ ps.wrapper
  have wrapperT : SeedWrapperPlacement (imageBase windows base .sha512) b (expandSHAEntry windows t) :=
    shaBase ▸ pt.wrapper
  obtain ⟨_, hashS, hashT, hashCount⟩ := seedWrapper_linkedTracePublic_count wrapperS wrapperT same.hash
  have clampObs : blockObservation expandClamp (expandDigest windows s) = blockObservation expandClamp (expandDigest windows t) := by
    rw [clamp_observed _ (access_live ps.clamp), clamp_observed _ (access_live pt.clamp), same.clampPC, same.clampDest]
  obtain ⟨_, pruneS, pruneT⟩ := seedReplay_matched ps.clamp pt.clamp clampObs
  have retObs : blockObservation expandRestore (expandClamped windows s) = blockObservation expandRestore (expandClamped windows t) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerReturn_tracePublic 72 4 same.retPC same.retSP (access_live ps.ret) (access_live pt.ret)
  obtain ⟨_, retS, retT⟩ := seedReplay_matched ps.ret pt.ret retObs
  have attach {auth state out code es} (p : MachineSeedReplay expandDecode (expandImage windows)
      (imageBase windows base .expand) auth state code es out) : LinkedReplay windows base auth state es out :=
    LinkedReplay.fromScalar (routine := .expand) (fun _ => rfl) p
  have beforeS := (((attach saveS).append (attach headS)).append (attach copyS)).append (attach argsS)
  have beforeT := (((attach saveT).append (attach headT)).append (attach copyT)).append (attach argsT)
  have afterS := (attach pruneS).append (attach retS)
  have afterT := (attach pruneT).append (attach retT)
  refine ⟨_, ((beforeS.append (call a s ps)).append hashS).append afterS,
    ((beforeT.append callT).append hashT).append afterT, ?_⟩
  have localCount : expandSave.length + expandDescriptorHeader.length + expandDescriptorPayload.length +
      expandHashArgs.length + expandClamp.length + expandRestore.length + 1 ≤ 128 := by decide +kernel
  simp only [List.length_append, List.length_cons, List.length_nil, saveS.event_count, headS.event_count,
    copyS.event_count, argsS.event_count, pruneS.event_count, retS.event_count]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem expand_linkedTracePublic {windows base a b s t}
    (ps : ExpandPlacement windows (imageBase windows base .expand) a s)
    (pt : ExpandPlacement windows (imageBase windows base .expand) b t)
    (same : ExpandPublicMatch windows s t) :
    ∃ events, LinkedReplay windows base a s events (expandReturned windows s) ∧
      LinkedReplay windows base b t events (expandReturned windows t) := by
  obtain ⟨events, a', b', _⟩ := expand_linkedTracePublic_count ps pt same
  exact ⟨events, a', b'⟩

end Crypto.Ed25519.PublicKey.X86_64
