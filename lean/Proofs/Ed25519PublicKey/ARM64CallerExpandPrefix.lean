import Proofs.Ed25519PublicKey.ARM64CallerDescriptor
import Proofs.Ed25519PublicKey.ARM64CallerExpandData

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)

structure ExpandPrefixResult (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  savedPC : (expandSaved s).pc = base + 32#64
  savedLive : (expandSaved s).status = .Running
  headerPC : (expandHeader s).pc = base + 56#64
  headerLive : (expandHeader s).status = .Running
  payloadPC : (expandPayload s).pc = base + 84#64
  payloadLive : (expandPayload s).status = .Running
  sitePC : (expandCallSite s).pc = base + 92#64
  siteLive : (expandCallSite s).status = .Running
  path : LinkedPath s (expandSHAEntry windows s)
  entry : (expandSHAEntry windows s).pc = base + expandHashOffset windows
  running : (expandSHAEntry windows s).status = .Running
  descriptor : (expandSHAEntry windows s).readReg64 .x0 = (expandSHAEntry windows s).sp
  stack : (expandSHAEntry windows s).sp = s.sp - 160#64
  destination : (expandSHAEntry windows s).readReg64 .x1 = s.readReg64 .x0
  offset : (expandSHAEntry windows s).mem.read64 ((expandSHAEntry windows s).sp + 8#64) = 24#64

private theorem payloadAddress_control (s : Arm64.State) :
    let out := runDecoded [.addSubImm .W64 .ADD .x15 .sp 0#12 false] s
    out.pc = s.pc + 4#64 ∧ out.status = s.status := ⟨rfl, rfl⟩

private theorem payloadStart_control (s : Arm64.State) :
    (expandPayloadEntry s).pc = (expandHeader s).pc + 4#64 ∧
    (expandPayloadEntry s).status = (expandHeader s).status :=
  payloadAddress_control (expandHeader s)

private theorem expandArgs_control (s : Arm64.State) :
    (runDecoded expandHashArgs s).pc = s.pc + 8#64 ∧ (runDecoded expandHashArgs s).status = s.status := by
  constructor
  · change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rfl

set_option maxRecDepth 8192 in
theorem expand_prefixFromEntry {windows : Bool} {base : Word} {s : Arm64.State}
    (frame : SnapshotFrameGrant s) (header : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (pc : s.pc = base) (live : s.status = .Running) (loaded : (expandProgram windows base).CodeLoaded s.mem) :
    ExpandPrefixResult windows base s := by
  obtain ⟨saved, savedPC, savedLive⟩ :=
    expand_linkedSaveFromCaller pc live loaded frame.aligned frame.frameAligned frame.write
  obtain ⟨headed, headPC, headLive⟩ :=
    expand_linkedHeaderFromCaller savedPC savedLive (saved.keepCode loaded) header
  have textHeader := headed.keepCode (saved.keepCode loaded)
  have native := snapshotCoordinate_effect (expandPayloadEntry s) .x1 0 24 (.inl rfl) payload
  have psLive : (expandPayload s).status = .Running := by
    rw [expandPayload_shape]
    exact native.status.trans ((payloadStart_control s).2.trans headLive)
  have psPC : (expandPayload s).pc = base + 84#64 := by
    rw [expandPayload_shape, native.pc, (payloadStart_control s).1, headPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have copied : ExpandPath windows base (expandHeader s) (expandPayload s) :=
    ExpandPath.fragment (expand_decodes windows).2.2.1 headPC textHeader psLive
  have view := expandArgs_control (expandPayload s)
  have sitePC : (expandCallSite s).pc = base + 92#64 := by
    rw [show (expandCallSite s).pc = _ from view.1, psPC, BitVec.add_assoc]
    rfl
  have siteLive : (expandCallSite s).status = .Running := view.2.trans psLive
  have args : ExpandPath windows base (expandPayload s) (expandCallSite s) :=
    ExpandPath.fragment (expand_decodes windows).2.2.2.1 psPC (copied.keepCode textHeader) siteLive
  obtain ⟨branch, call⟩ := expandCall_replays windows base (expandCallSite s) sitePC
    (args.keepCode (copied.keepCode textHeader)) siteLive
  have forms : [expandCall windows].all linkedInstruction = true := by cases windows <;> decide +kernel
  have path := ((saved.trans headed).trans copied).trans args
  have desc := (expandArgumentDescriptor windows s).trans (expandArgumentStack windows s).symm
  have stack := (expandArgumentStack windows s).trans ((expandPayload_stack s payload).trans
    ((expandPayloadEntry_effect s).1.trans ((expandHeader_effect (expandSaved s) header).1.trans (expandSaved_sp s frame))))
  have offset := expandDescriptorOffset windows s header payload
  rw [desc] at offset
  exact ⟨savedPC, savedLive, headPC, headLive, psPC, psLive, sitePC, siteLive, path.linked.trans (LinkedPath.from branch forms), call.target, call.live.trans siteLive, desc, stack,
    (expandSHAEntry_destination windows s).1, offset⟩

end Crypto.Ed25519.PublicKey.ARM64
