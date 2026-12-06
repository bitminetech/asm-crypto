import Proofs.SHA512OneShot.X86CallerUpdateEntryTrace
import Proofs.SHA512OneShot.X86CallerUpdateFront

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (Event)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText SHAUpdateSaveMemory SHAUpdateDescriptorMemory
  seedUpdate_saveFromMemory seedUpdate_descriptorFromMemory updateSave_regs seedWrapper_updateSavedCount
  blockObservation_eq_scalar callerEnter_tracePublic)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem callerFrameAt {base s m extent auth} (call : CallerEntry base s m extent auth)
    (back offset : Nat) (width : back ≤ 1032) (within : offset < back) :
    (callMemory base s extent).frame.Contains (s.regs.get .rsp - BitVec.ofNat 64 back + BitVec.ofNat 64 offset) := by
  have adjust : s.regs.get .rsp - BitVec.ofNat 64 back =
      s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 (1032 - back) := by
    have total : 1032#64 = BitVec.ofNat 64 back + BitVec.ofNat 64 (1032 - back) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le width]
    rw [total, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [adjust, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.memory.frameValid _ (by change 1032 - back + offset < 1032; omega)

private theorem updateFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode updateImage (base + 176#64) v = routineFetch base .update v :=
  fun _ => rfl

private def noPartialEvents (pc : Val) : List Event :=
  [(pc, updateNoPartialCode[0]!, []), (pc + 3#64, updateNoPartialCode[1]!, [])]

private theorem noPartial_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateNoPartialCode s = noPartialEvents s.rip := by
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    blockObservation, updateNoPartialCode, noPartialEvents, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags]

private theorem savedControls {base s m extent auth} (call : CallerEntry base s m extent auth) :
    (updateSaved (wrapperUpdateEntry s)).rip = base + 190#64 ∧ (updateSaved (wrapperUpdateEntry s)).ms = none := by
  have e := callerUpdateEntry call
  rw [show updateSaved (wrapperUpdateEntry s) = _ from caller_enter_execution (wrapperUpdateEntry s) 8#64 4 e.live]
  have state := entered_caller_state (wrapperUpdateEntry s) 8#64 4
  refine ⟨?_, state.1.trans e.live⟩
  rw [state.2.1, e.pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
private theorem saveMemory {base s m extent auth es} (call : CallerEntry base s m extent auth)
    (path : LinkedReplay base (logicalAuthority base s m extent) s es (wrapperUpdateEntry s)) :
    SHAUpdateSaveMemory (base + 176#64) (logicalAuthority base s m extent) (wrapperUpdateEntry s) := by
  have entry := callerUpdateEntry call
  have code := codeAuthority call updateImage 176 (by decide +kernel)
  refine ⟨entry.pc, entry.live, path.keepsText call.image.stream code, code, ?_⟩
  intro j width
  rw [show (wrapperUpdateEntry s).regs.get .rsp = _ from entry.stack, BitVec.sub_sub]
  have hit := callerFrameAt call 320 j (by decide) (by omega)
  exact ⟨call.canonical _ (.inr (.inr hit)), .inr hit⟩

set_option maxRecDepth 8192 in
private theorem descMemory {base s m extent auth es} (call : CallerEntry base s m extent auth)
    (path : LinkedReplay base (logicalAuthority base s m extent) s es (updateSaved (wrapperUpdateEntry s))) :
    SHAUpdateDescriptorMemory (base + 176#64) (logicalAuthority base s m extent) (updateSaved (wrapperUpdateEntry s)) := by
  have ctrl := savedControls call
  have entry := callerUpdateEntry call
  have regs := updateSave_regs entry.live
  have code := codeAuthority call updateImage 176 (by decide +kernel)
  refine ⟨ctrl.2, (by rw [BitVec.add_assoc]; exact ctrl.1), path.keepsText call.image.stream code, code, ?_, ?_⟩
  · intro j width
    rw [regs.2, entry.descriptor]
    have hit := caller_region_contains_offset (callMemory base s extent).header call.memory.header_valid j width
    exact ⟨call.canonical _ (.inl (.inl (.inl (call.memory.header_inside hit)))), .inl (.inl hit)⟩
  · intro j width
    rw [regs.1, entry.ctx]
    have place (p : Val) : p - 264#64 + 64#64 = p - 200#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [place]
    have hit := callerFrameAt call 200 j (by decide) (by omega)
    exact ⟨call.canonical _ (.inr (.inr hit)), .inl (.inr (.inr (.inl hit))), .inr hit⟩

set_option maxRecDepth 8192 in
private theorem noPartialPlacement {base s m extent auth es} (call : CallerEntry base s m extent auth)
    (path : LinkedReplay base (logicalAuthority base s m extent) s es (updateDescriptor (wrapperUpdateEntry s))) :
    UpdateAccess (base + 176#64) (logicalAuthority base s m extent) (updateDescriptor (wrapperUpdateEntry s))
      updateNoPartialCode := by
  have entry := callerUpdateEntry call
  have d := updateDescriptor_effect _ (savedControls call).2
  have pc : (updateDescriptor (wrapperUpdateEntry s)).rip = base + 176#64 + BitVec.ofNat 64 47 := by
    rw [show (updateDescriptor (wrapperUpdateEntry s)).rip = _ from d.pc, (savedControls call).1, BitVec.add_assoc,
      BitVec.add_assoc]
    rfl
  have code := codeAuthority call updateImage 176 (by decide +kernel)
  exact fragmentPlacement_fromText (by decide +kernel) pc (path.keepsText call.image.stream code) code
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ (callerUpdateFront call).live

set_option maxRecDepth 8192 in
theorem callerUpdateFront_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) s events (updateSkippedPartial (wrapperUpdateEntry s)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t events (updateSkippedPartial (wrapperUpdateEntry t)) ∧
      events.length ≤ 160 := by
  obtain ⟨_, initS, initT, initCount⟩ := callerUpdateEntry_trace left right sp
  have a := callerUpdateEntry left
  have b := callerUpdateEntry right
  have astack := a.stack.trans ((congrArg (fun p : Val => p - 272#64) sp).trans b.stack.symm)
  have saveEq : blockObservation updateSaveCode (wrapperUpdateEntry s) = blockObservation updateSaveCode (wrapperUpdateEntry t) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 8 4 (a.pc.trans b.pc.symm) astack a.live b.live
  obtain ⟨_, saveS, saveT⟩ := seedReplay_matched (seedUpdate_saveFromMemory (saveMemory left initS))
    (seedUpdate_saveFromMemory (saveMemory right initT)) saveEq
  have p := initS.append (LinkedReplay.fromScalar (updateFetch base) saveS)
  have q := initT.append (LinkedReplay.fromScalar (updateFetch base) saveT)
  have da := descMemory left p
  have db := descMemory right q
  have ra := updateSave_regs a.live
  have rb := updateSave_regs b.live
  have equalCtx := ra.1.trans (a.ctx.trans ((congrArg (fun p : Val => p - 264#64) sp).trans
    (b.ctx.symm.trans rb.1.symm)))
  have equalDesc := ra.2.trans (a.descriptor.trans (input.trans (b.descriptor.symm.trans rb.2.symm)))
  obtain ⟨_, descS, descT⟩ := seedReplay_matched (seedUpdate_descriptorFromMemory da)
    (seedUpdate_descriptorFromMemory db) (updateDescriptor_observedMatch da.live db.live (da.pc.trans db.pc.symm)
      equalCtx equalDesc)
  have p' := p.append (LinkedReplay.fromScalar (updateFetch base) descS)
  have q' := q.append (LinkedReplay.fromScalar (updateFetch base) descT)
  have va := updateDescriptor_effect _ da.live
  have vb := updateDescriptor_effect _ db.live
  have descPC := va.pc.trans ((congrArg (fun p : Val => p + 33#64) (da.pc.trans db.pc.symm)).trans vb.pc.symm)
  obtain ⟨_, skipS, skipT⟩ := seedReplay_matched (noPartialPlacement left p') (noPartialPlacement right q')
    (by
      change blockObservation updateNoPartialCode (run updateDescriptorCode (updateSaved (wrapperUpdateEntry s))) =
        blockObservation updateNoPartialCode (run updateDescriptorCode (updateSaved (wrapperUpdateEntry t)))
      rw [noPartial_observed _ va.live, noPartial_observed _ vb.live, descPC])
  refine ⟨_, p'.append (LinkedReplay.fromScalar (updateFetch base) skipS),
    q'.append (LinkedReplay.fromScalar (updateFetch base) skipT), ?_⟩
  simp only [List.length_append, saveS.event_count, descS.event_count, skipS.event_count]
  have limit : updateSaveCode.length + updateDescriptorCode.length + updateNoPartialCode.length ≤ 28 := by decide +kernel
  omega

end Crypto.SHA512OneShot.X86_64
