import Proofs.SHA512Block.X86SeedFinal
import Proofs.SHA512Block.X86SeedFinalPreludeTrace
import Proofs.SHA512Block.X86SeedFinalDigest
import Proofs.SHA512Block.X86SeedUpdatePublicTrace
import Proofs.SHA512Block.X86OneBlockPublicTrace

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (decodeAt)

private def finalCallEvent (s : Cpu) : Event := (s.rip, seedCall 116#64, seedCallAccess s)

structure SeedFinalObserved (base : Val) (auth : Authority) (s : Cpu) (before call compress after : List Event) : Prop where
  prelude : ∃ code, MachineSeedReplay seedDecode finalImage base auth s code before (finalCallSite s)
  callStep : SeedCallView finalImage base auth (finalCallSite s) (finalBlockEntry s) 116#64
  callTrace : call = [finalCallEvent (finalCallSite s)]
  block : ∃ code, BlockReplay (base + 272#64) auth (finalBlockEntry s) code compress (finalCompressed s)
  finish : ∃ code, MachineSeedReplay seedDecode finalImage base auth (finalCompressed s) code after (finalReturned s)

structure SeedFinalPublicMatch (s t : Cpu) : Prop where
  entry : SeedFinalPreludePublicMatch s t
  callSP : (finalCallSite s).regs.get .rsp = (finalCallSite t).regs.get .rsp
  block : CompressionPublicMatch (finalBlockEntry s) (finalBlockEntry t)
  digestPC : (finalCompressed s).rip = (finalCompressed t).rip
  digestSource : (finalCompressed s).regs.get .rbx = (finalCompressed t).regs.get .rbx
  digestTarget : (finalCompressed s).regs.get .rbp = (finalCompressed t).regs.get .rbp
  restorePC : (finalDigestStored s).rip = (finalDigestStored t).rip
  restoreSP : (finalDigestStored s).regs.get .rsp = (finalDigestStored t).regs.get .rsp

private theorem access_live {base auth s i tail} (p : FinalAccess base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

set_option maxRecDepth 8192 in
theorem seedFinal_linkedReplayPublic_count {base a b s t}
    (ps : SeedFinalPlacement base a s) (pt : SeedFinalPlacement base b t)
    (same : SeedFinalPublicMatch s t) :
    ∃ before call compress after, SeedFinalObserved base a s before call compress after ∧
      SeedFinalObserved base b t before call compress after ∧ (before ++ call ++ compress ++ after).length ≤ 12000 := by
  obtain ⟨_, _, preludeS, preludeT, preludeCount⟩ := seedFinalPrelude_linkedReplayPublic_count ps.prelude pt.prelude same.entry
  have decoded : decodeAt seedDecode finalImage 151 = some (seedCall 116#64) := wrapper_calls.2.2.2
  have callS := seedCall_replays finalImage base a (finalCallSite s) 151 116#64 (by decide) decoded ps.call
  have callT := seedCall_replays finalImage base b (finalCallSite t) 151 116#64 (by decide) decoded pt.call
  have callSame : finalCallEvent (finalCallSite s) = finalCallEvent (finalCallSite t) := by
    unfold finalCallEvent seedCallAccess
    rw [ps.call.site, pt.call.site, same.callSP]
  obtain ⟨_, _, blockS, blockT, blockCount⟩ := oneBlock_linkedReplayPublic_count ps.compressor pt.compressor ps.data pt.data same.block
  obtain ⟨_, emitS, emitT⟩ := seedReplay_matched ps.digest pt.digest
    (finalEmit_observedMatch (access_live ps.digest) (access_live pt.digest) same.digestPC same.digestSource same.digestTarget)
  have finish : blockObservation finalRestoreCode (finalDigestStored s) =
      blockObservation finalRestoreCode (finalDigestStored t) :=
    updateReturn_observed same.restorePC same.restoreSP (access_live ps.ret) (access_live pt.ret)
  obtain ⟨_, retS, retT⟩ := seedReplay_matched ps.ret pt.ret finish
  refine ⟨_, _, _, _,
    ⟨⟨_, preludeS⟩, callS, rfl, ⟨_, blockS⟩, ⟨_, seedReplay_append emitS retS⟩⟩,
    ⟨⟨_, preludeT⟩, callT, congrArg List.singleton callSame, ⟨_, blockT⟩, ⟨_, seedReplay_append emitT retT⟩⟩, ?_⟩
  have finishCount : finalEmitCode.length + finalRestoreCode.length ≤ 128 := by decide +kernel
  simp only [List.length_append, List.length_cons, List.length_nil, emitS.event_count, retS.event_count]
  omega

set_option maxRecDepth 8192 in
theorem seedFinal_linkedReplayPublic {base a b s t}
    (ps : SeedFinalPlacement base a s) (pt : SeedFinalPlacement base b t)
    (same : SeedFinalPublicMatch s t) :
    ∃ before call compress after, SeedFinalObserved base a s before call compress after ∧
      SeedFinalObserved base b t before call compress after := by
  obtain ⟨pre, jump, block, post, a', b', _⟩ := seedFinal_linkedReplayPublic_count ps pt same
  exact ⟨pre, jump, block, post, a', b'⟩

end Crypto.SHA512Block.X86_64
