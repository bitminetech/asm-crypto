import Proofs.SHA512OneShot.X86LastCompressionTrace
import Proofs.SHA512OneShot.X86CallerReturn
import Proofs.Ed25519PublicKey.X86SHAFinalReturnAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (blockObservation_eq_scalar callerReturn_tracePublic
  SHAFinalReturnMemory SHAWrapperReturnMemory seedSHAFinalReturn_fromMemory seedSHAWrapperReturn_fromMemory)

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

private structure DigestReturnSite (base : Val) (auth : Authority) (s body : Cpu) : Prop where
  placed : SHAFinalReturnMemory (base + 400#64) auth body
  frame : body.regs.get .rsp = s.regs.get .rsp - 328#64

set_option maxRecDepth 8192 in
private theorem callerDigestReturnSite {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded finalImage (base + 400#64) (callerDigestDone s m)) :
    DigestReturnSite base (logicalAuthority base s m extent) s (callerDigestDone s m) := by
  let body := callerDigestDone s m
  have site := callerFinalizeSite call
  have done := finalBody_result (callerFinalizeSaved s m) (BitVec.ofNat 64 m.bytes.size)
    (firstPadBlock m.bytes.data) (lastPadBlock m.bytes.data) (callerFinalBodyInput call)
  have stack : body.regs.get .rsp = s.regs.get .rsp - 328#64 := done.stack.trans site.stack
  refine ⟨⟨?_, text, codeAuthority call finalImage 400 (by decide +kernel), done.live, ?_, ?_⟩, stack⟩
  · rw [show body.rip = _ from done.cursor, site.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · have link := callerFinalReturn_link call
    rw [BitVec.add_assoc, show 8#64 + 48#64 = 56#64 by rfl] at link
    rw [link]
    exact call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid 53 (by change 53 < 2512; decide)))))
  · intro j fit
    have savedSlots : body.regs.get .rsp + 8#64 = s.regs.get .rsp - 320#64 := by
      rw [stack]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [savedSlots]
    exact frameByte_read call 320 j (by decide) (by omega)

set_option maxRecDepth 8192 in
private theorem wrapperReturnSite {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded wrapperImage base (callerFinalized s m)) :
    SHAWrapperReturnMemory base (logicalAuthority base s m extent) (callerFinalized s m) := by
  let u := callerFinalized s m
  have ret := callerFinalReturn call
  have code : Crypto.Poly1305.X86_64.CodeAuthority wrapperImage base (logicalAuthority base s m extent) := by
    simpa using codeAuthority call wrapperImage 0 (by decide +kernel)
  refine ⟨ret.pc, text, code, ret.live, ?_, ?_⟩
  · rw [show u.regs.get .rsp = _ from ret.stack, BitVec.sub_add_cancel, show u.mem = _ from ret.memory, callerLinkWord call]
    exact call.linkCanonical
  · intro j fit
    have frame : u.regs.get .rsp + 216#64 = s.regs.get .rsp - 48#64 := by
      rw [show u.regs.get .rsp = _ from ret.stack]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [frame]
    by_cases inFrame : j < 48
    · exact frameByte_read call 48 j (by decide) inFrame
    · have pos : s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j = s.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
        conv_lhs => rw [show j = 48 + (j - 48) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      rw [pos]
      have hit := caller_region_contains_offset _ call.linkValid (j - 48) (by change j - 48 < 8; omega)
      exact ⟨call.canonical _ (.inl (.inr hit)), .inr hit⟩

private theorem wrapperFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode wrapperImage base v = routineFetch base .wrapper v := by
  intro v
  simp [routineFetch, Routine.image, Routine.address, Routine.offset]

set_option maxRecDepth 8192 in
theorem callerReturn_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (textS : loaded finalImage (base + 400#64) (callerDigestDone s m))
    (textT : loaded finalImage (base + 400#64) (callerDigestDone t n))
    (wrapS : loaded wrapperImage base (callerDigestDone s m))
    (wrapT : loaded wrapperImage base (callerDigestDone t n)) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) (callerDigestDone s m) es (callerReturned s m) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (callerDigestDone t n) es (callerReturned t n) ∧
      es.length ≤ 20 := by
  have u := callerDigestReturnSite left textS
  have v := callerDigestReturnSite right textT
  have obs : blockObservation finalRestoreCode (callerDigestDone s m) = blockObservation finalRestoreCode (callerDigestDone t n) :=
    updateReturn_observed (u.placed.pc.trans v.placed.pc.symm)
      (u.frame.trans ((congrArg (fun p : Val => p - 328#64) sp).trans v.frame.symm)) u.placed.live v.placed.live
  obtain ⟨_, p, q⟩ := seedReplay_matched (seedSHAFinalReturn_fromMemory u.placed) (seedSHAFinalReturn_fromMemory v.placed) obs
  have innerS : LinkedReplay base (logicalAuthority base s m extentS) (callerDigestDone s m) _ (callerFinalized s m) :=
    LinkedReplay.fromScalar (finalFetch base) p
  have innerT : LinkedReplay base (logicalAuthority base t n extentT) (callerDigestDone t n) _ (callerFinalized t n) :=
    LinkedReplay.fromScalar (finalFetch base) q
  have cs : Crypto.Poly1305.X86_64.CodeAuthority wrapperImage base (logicalAuthority base s m extentS) := by
    simpa using codeAuthority left wrapperImage 0 (by decide +kernel)
  have ct : Crypto.Poly1305.X86_64.CodeAuthority wrapperImage base (logicalAuthority base t n extentT) := by
    simpa using codeAuthority right wrapperImage 0 (by decide +kernel)
  have retS := wrapperReturnSite left (innerS.keepsText wrapS cs)
  have retT := wrapperReturnSite right (innerT.keepsText wrapT ct)
  have passS := callerFinalReturn left
  have passT := callerFinalReturn right
  have matched := wrapperRestore_observed retS.live retT.live (retS.pc.trans retT.pc.symm)
    (passS.stack.trans ((congrArg (fun p : Val => p - 264#64) sp).trans passT.stack.symm))
  obtain ⟨_, p', q'⟩ := seedReplay_matched (seedSHAWrapperReturn_fromMemory retS) (seedSHAWrapperReturn_fromMemory retT) matched
  exact ⟨_, innerS.append (LinkedReplay.fromScalar (wrapperFetch base) p'),
    innerT.append (LinkedReplay.fromScalar (wrapperFetch base) q'), by rw [List.length_append, p.event_count, p'.event_count]; decide +kernel⟩

end Crypto.SHA512OneShot.X86_64
