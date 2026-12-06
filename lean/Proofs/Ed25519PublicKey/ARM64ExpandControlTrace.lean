import Proofs.Ed25519PublicKey.ARM64CallerDescriptor
import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace
import Proofs.Ed25519PublicKey.ARM64SnapshotTrace
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment needsFlags)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

theorem expandFragment_tracePublic_count {windows : Bool} {base : Word} {s t : Arm64.State} {off : Nat}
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

theorem expandFragment_tracePublic {windows : Bool} {base : Word} {s t : Arm64.State} {off : Nat}
    {code : List Arm64.Instr} {known : List (BitVec 5)}
    (checked : checkStraightLine (expandProgram windows) off code = true)
    (pub : checkPublicFragment known code = true) (flags : needsFlags code = false)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (same : PublicRegisters known s t) :
    ∃ es, LinkedReplay s es (runDecoded code s) ∧ LinkedReplay t es (runDecoded code t) ∧
      PublicRegisters known (runDecoded code s) (runDecoded code t) := by
  obtain ⟨es, a, b, done, _⟩ := expandFragment_tracePublic_count checked pub flags pcS pcT textS textT liveS liveT same
  exact ⟨es, a, b, done⟩

theorem expandSave_tracePublic_count {windows : Bool} {base : Word} {s t : Arm64.State}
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

theorem expandHeader_tracePublic_count {windows : Bool} {base : Word} {s t : Arm64.State}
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
    expandDescriptorPayload = expandPayloadAllocation ++ snapshotCoordinate .x1 0 24 := rfl

private theorem expandPayloadAllocation_observations (s : Arm64.State) :
    decodedEvents expandPayloadAllocation s = [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] := rfl

theorem expandPayload_tracePublic_count {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (b : CoordinateSnapshotGrant (expandPayloadEntry t) .x1 0 24)
    (pcS : (expandHeader s).pc = base + 56#64) (pcT : (expandHeader t).pc = base + 56#64)
    (textS : (expandProgram windows base).CodeLoaded (expandHeader s).mem)
    (textT : (expandProgram windows base).CodeLoaded (expandHeader t).mem)
    (liveS : (expandPayload s).status = .Running) (liveT : (expandPayload t).status = .Running)
    (sp : (expandHeader s).sp = (expandHeader t).sp)
    (src : (expandHeader s).readReg64 .x1 = (expandHeader t).readReg64 .x1) :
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
  have copy := snapshotCoordinate_tracePublic .x1 0 24 (.inl rfl) a b workPC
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

set_option maxRecDepth 8192 in
theorem expandSave_tracePublic {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : SnapshotFrameGrant s) (b : SnapshotFrameGrant t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : (expandSaved s).status = .Running) (liveT : (expandSaved t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (expandSaved s) ∧ LinkedReplay t es (expandSaved t) := by
  obtain ⟨es, a', b', _⟩ := expandSave_tracePublic_count a b pcS pcT textS textT liveS liveT sp
  exact ⟨es, a', b'⟩

set_option maxRecDepth 8192 in
theorem expandHeader_tracePublic {windows : Bool} {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 32#64) (pcT : t.pc = base + 32#64)
    (textS : (expandProgram windows base).CodeLoaded s.mem) (textT : (expandProgram windows base).CodeLoaded t.mem)
    (liveS : (runDecoded expandDescriptorHeader s).status = .Running)
    (liveT : (runDecoded expandDescriptorHeader t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded expandDescriptorHeader s) ∧
      LinkedReplay t es (runDecoded expandDescriptorHeader t) ∧
      (runDecoded expandDescriptorHeader s).sp = (runDecoded expandDescriptorHeader t).sp := by
  obtain ⟨es, a', b', st, _⟩ := expandHeader_tracePublic_count pcS pcT textS textT liveS liveT sp
  exact ⟨es, a', b', st⟩

set_option maxRecDepth 8192 in
theorem expandPayload_tracePublic {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (b : CoordinateSnapshotGrant (expandPayloadEntry t) .x1 0 24)
    (pcS : (expandHeader s).pc = base + 56#64) (pcT : (expandHeader t).pc = base + 56#64)
    (textS : (expandProgram windows base).CodeLoaded (expandHeader s).mem)
    (textT : (expandProgram windows base).CodeLoaded (expandHeader t).mem)
    (liveS : (expandPayload s).status = .Running) (liveT : (expandPayload t).status = .Running)
    (sp : (expandHeader s).sp = (expandHeader t).sp)
    (src : (expandHeader s).readReg64 .x1 = (expandHeader t).readReg64 .x1) :
    ∃ es, LinkedReplay (expandHeader s) es (expandPayload s) ∧ LinkedReplay (expandHeader t) es (expandPayload t) := by
  obtain ⟨es, a', b', _⟩ := expandPayload_tracePublic_count a b pcS pcT textS textT liveS liveT sp src
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
