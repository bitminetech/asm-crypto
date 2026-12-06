import Proofs.SHA512OneShot.X86CallerPadTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants fragmentDataGrants_fromObservations
  fragmentPlacement_fromText)

structure PadBranchRead (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  pc : s.rip = base + 59#64
  live : s.ms = none
  countReadable : ∀ j < 8, canonical (s.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rbx + 64#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem branchPlacement {base auth s count} (entry : PadBranchRead base auth s)
    (stored : s.mem.readSize .q (s.regs.get .rbx + 64#64) = count) :
    FinalAccess base auth s finalOnlyOneBlock := by
  have data : observedDataGrants auth finalOnlyOneBlock s := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalOnlyOneBlock, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation finalOnlyOneBlock s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [oneBlock_observed s entry.live] at listed
      change a ∈ [⟨false, s.regs.get .rbx + 64#64, 8⟩] at listed
      rw [List.mem_singleton] at listed
      subst a
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      exact entry.countReadable j fit
  have target : canonical (s.rip + 50#64) = true := by
    rw [entry.pc, BitVec.add_assoc]
    exact (entry.code.code 109 (by decide +kernel)).1
  exact fragmentPlacement_fromText (off := 59) (by decide +kernel) entry.pc entry.text entry.code data
    (padBranch_effect s count entry.live stored (fun _ => target)).live

set_option maxRecDepth 8192 in
theorem callerPadBranchAccess {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded finalImage (base + 400#64) (callerPadded s m)) :
    PadBranchRead (base + 400#64) (logicalAuthority base s m extent) (callerPadded s m) := by
  have site := callerFinalizeSite call
  have view := callerPadRegisters call
  refine ⟨text, codeAuthority call finalImage 400 (by decide +kernel), ?_, view.live, ?_⟩
  · rw [(callerPaddedResult call).cursor, site.pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  · intro j fit
    rw [view.context, site.context]
    have shift : s.regs.get .rsp - 264#64 + 64#64 = s.regs.get .rsp - 200#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [shift]
    exact frameByte_read call 200 j (by decide) (by omega)

set_option maxRecDepth 8192 in
theorem callerPadBranch_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (textS : loaded finalImage (base + 400#64) (callerPadded s m))
    (textT : loaded finalImage (base + 400#64) (callerPadded t n)) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) (callerPadded s m) es (chooseLength (callerPadded s m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (callerPadded t n) es (chooseLength (callerPadded t n)) ∧
      es.length = 4 := by
  have us := callerPadBranchAccess left textS
  have vs := callerPadBranchAccess right textT
  have u := callerPadRegisters left
  have v := callerPadRegisters right
  have siteU := callerFinalizeSite left
  have siteV := callerFinalizeSite right
  have observe : blockObservation finalOnlyOneBlock (callerPadded s m) =
      blockObservation finalOnlyOneBlock (callerPadded t n) := by
    rw [oneBlock_observed _ us.live, oneBlock_observed _ vs.live, us.pc, vs.pc, u.context, v.context,
      siteU.context, siteV.context, sp]
  obtain ⟨_, p, q⟩ := seedReplay_matched (branchPlacement us (callerPadded_count left))
    (branchPlacement vs (callerPadded_count right)) observe
  exact ⟨_, LinkedReplay.fromScalar (finalFetch base) p, LinkedReplay.fromScalar (finalFetch base) q,
    p.event_count.trans rfl⟩

end Crypto.SHA512OneShot.X86_64
