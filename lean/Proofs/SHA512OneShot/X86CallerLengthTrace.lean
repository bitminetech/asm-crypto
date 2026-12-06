import Proofs.SHA512OneShot.X86CallerPreparedLength
import Proofs.SHA512OneShot.X86WrittenLength
import Proofs.SHA512OneShot.X86CallerFinalizeTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants fragmentDataGrants_fromObservations
  fragmentPlacement_fromText)

structure LengthReadWrite (base : Val) (auth : Authority) (start : Cpu) : Prop where
  text : loaded finalImage base start
  code : CodeAuthority finalImage base auth
  pc : start.rip = base + 109#64
  live : start.ms = none
  read : ∀ j < 8, canonical (start.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (start.regs.get .rbx + 64#64 + BitVec.ofNat 64 j)
  write : ∀ j, 112 ≤ j → j < 128 → canonical (start.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (start.regs.get .r12 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem lengthPlacement {base auth start count} (entry : LengthReadWrite base auth start)
    (stored : start.mem.readSize .q (start.regs.get .rbx + 64#64) = count) :
    FinalAccess base auth start finalLengthCode := by
  have data : observedDataGrants auth finalLengthCode start := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalLengthCode, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation finalLengthCode start).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [length_observed start entry.live] at listed
      change a ∈ [⟨false, start.regs.get .rbx + 64#64, 8⟩,
        ⟨true, start.regs.get .r12 + 112#64, 8⟩, ⟨true, start.regs.get .r12 + 120#64, 8⟩] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      rcases listed with rfl | rfl | rfl
      · exact entry.read j fit
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.write (112 + j) (by omega) (by change j < 8 at fit; omega)
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.write (120 + j) (by omega) (by change j < 8 at fit; omega)
  have before := lengthRead_effect start entry.live count stored
  have after := finalLengthStore_effect (finalLengthReady start) before.live
  have split : run finalLengthCode start = finalLengthDone start := by
    unfold finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  exact fragmentPlacement_fromText (off := 109) (by decide +kernel) entry.pc entry.text entry.code data
    (by rw [split]; exact after.live)

set_option maxRecDepth 8192 in
private theorem callerLengthAccess {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded finalImage (base + 400#64) (callerPreparedLength s m)) :
    LengthReadWrite (base + 400#64) (logicalAuthority base s m extent) (callerPreparedLength s m) := by
  have site := callerPreparedLength_site call
  refine ⟨text, codeAuthority call finalImage 400 (by decide +kernel), ?_, site.live, ?_, ?_⟩
  · rw [site.pc, BitVec.add_assoc]; rfl
  · intro j fit
    rw [site.context]
    have shift : s.regs.get .rsp - 264#64 + 64#64 = s.regs.get .rsp - 200#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [shift]
    exact frameByte_read call 200 j (by decide) (by omega)
  · intro j _ fit
    rw [site.buffer]
    have shift : s.regs.get .rsp - 264#64 + 72#64 = s.regs.get .rsp - 192#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [shift]
    exact frameByte_write call 192 j (by decide) (by omega)

set_option maxRecDepth 8192 in
theorem callerLength_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (textS : loaded finalImage (base + 400#64) (callerPreparedLength s m))
    (textT : loaded finalImage (base + 400#64) (callerPreparedLength t n)) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) (callerPreparedLength s m) es
        (finalLengthDone (callerPreparedLength s m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (callerPreparedLength t n) es
        (finalLengthDone (callerPreparedLength t n)) ∧ es.length = 8 := by
  have u := callerLengthAccess left textS
  have v := callerLengthAccess right textT
  have su := callerPreparedLength_site left
  have sv := callerPreparedLength_site right
  have sameObs : blockObservation finalLengthCode (callerPreparedLength s m) =
      blockObservation finalLengthCode (callerPreparedLength t n) := by
    rw [length_observed _ u.live, length_observed _ v.live, su.pc, sv.pc, su.context, sv.context, su.buffer, sv.buffer, sp]
  obtain ⟨_, p, q⟩ := seedReplay_matched (lengthPlacement u su.count) (lengthPlacement v sv.count) sameObs
  have assembled (x : Cpu) : run finalLengthCode x = finalLengthDone x := by
    unfold finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  exact ⟨_, assembled _ ▸ LinkedReplay.fromScalar (finalFetch base) p,
    assembled _ ▸ LinkedReplay.fromScalar (finalFetch base) q, p.event_count.trans rfl⟩

end Crypto.SHA512OneShot.X86_64
