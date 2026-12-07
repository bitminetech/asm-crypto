import Proofs.SHA512Blocks.X86OrdinaryExtraFinal
import Proofs.SHA512OneShot.X86LengthEncoding
import Proofs.SHA512Block.X86SeedFinalPreludeTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot.X86_64 (lengthRead_effect length_keepsReg)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants fragmentDataGrants_fromObservations
  fragmentPlacement_fromText fragment_keepsOtherText)

structure LengthReadWrite (base : Val) (auth : Authority) (start : Cpu) : Prop where
  text : loaded final base start
  code : CodeAuthority final base auth
  pc : start.rip = base + 115#64
  live : start.ms = none
  read : ∀ j < 8, canonical (start.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (start.regs.get .rbx + 64#64 + BitVec.ofNat 64 j)
  write : ∀ j, 112 ≤ j → j < 128 → canonical (start.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (start.regs.get .r12 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem lengthPlacement {base auth start count} (entry : LengthReadWrite base auth start)
    (stored : start.mem.readSize .q (start.regs.get .rbx + 64#64) = count) :
    RepairedFinalAccess base auth start finalLengthCode := by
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
  exact fragmentPlacement_fromText (off := 115) (by decide +kernel) entry.pc entry.text entry.code data
    (by rw [split]; exact after.live)

structure LengthInput (base : Val) (root ready : Cpu) (m : ByteList) : Prop where
  pc : ready.rip = base + 496#64 + 115#64
  live : ready.ms = none
  stack : ready.regs.get .rsp = root.regs.get .rsp - 328#64
  context : ready.regs.get .rbx = root.regs.get .rsp - 264#64
  buffer : ready.regs.get .r12 = root.regs.get .rsp - 192#64
  output : ready.regs.get .rbp = root.regs.get .rsi
  count : ready.mem.readSize .q (root.regs.get .rsp - 264#64 + 64#64) = ordinaryLength m
  text : loaded final (base + 496#64) ready
  image : ∀ p, (⟨base, 2624⟩ : Region).Contains p → ready.mem.read p = root.mem.read p

theorem ordinaryLengthInput {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    LengthInput base s (finalLengthSite f (ordinaryLength m)) m := by
  let length := ordinaryLength m
  let f := arbitraryFinalEntry s length
  let stage := finalLengthSite f length
  have tail : length.toNat % 128 = tailLength m := ordinaryTailLength caller
  change LengthInput base s stage m
  by_cases short : tailLength m < 112
  · have take : stage = selected f length := by
      change finalLengthSite f length = _
      rw [finalLengthSite, tail, if_pos short]
    rw [take]
    have before := ordinarySelected caller
    exact ⟨before.cursor.trans (by rw [if_pos short]), before.live, before.stack, before.context,
      before.buffer, before.output, before.count, before.text, ordinarySelectedImageByte caller⟩
  · have take : stage = cleared (selected f length) := by
      change finalLengthSite f length = _
      rw [finalLengthSite, tail, if_neg short]
    rw [take]
    have before := ordinaryExtraFinal caller (by omega)
    exact ⟨before.cursor, before.live, before.stack, before.context, before.buffer, before.output, before.count,
      before.text, before.image⟩

structure OrdinaryLastDispatch (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  length : RepairedFinalAccess (base + 496#64) rights
    (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)) finalLengthCode
  dispatch : FinalDigestDispatch base rights s
    (lengthWords (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))) false
  compression : Subcall (lastEntry (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))) 1#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3300000 in
theorem ordinaryLastDispatch {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : OrdinaryLastDispatch base (logicalAuthority base s m extent) s m := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let ready := finalLengthSite f (ordinaryLength m)
  let after := lengthWords ready
  let rights := logicalAuthority base s m extent
  have args := ordinaryLengthInput caller
  have rules := codeAuthority caller final 496 (by decide +kernel)
  have read (j : Nat) (fit : j < 8) : canonical (ready.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (ready.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) := by
    rw [show ready.regs.get .rbx = _ from args.context, callerFrameAddress s 264 (by decide),
      BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 768 = 768#64 from rfl,
      ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have yes := caller_region_contains_offset _ caller.memory.frameValid (768 + (64 + j))
      (by change 768 + (64 + j) < 1032; omega)
    exact ⟨caller.canonical _ (.inr (.inr yes)), .inl (.inr (.inr (.inl yes)))⟩
  have write (j : Nat) (_ : 112 ≤ j) (fit : j < 128) :
      canonical (ready.regs.get .r12 + BitVec.ofNat 64 j) = true ∧ rights.writable (ready.regs.get .r12 + BitVec.ofNat 64 j) := by
    rw [show ready.regs.get .r12 = _ from args.buffer, callerFrameAddress s 192 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    have yes := caller_region_contains_offset _ caller.memory.frameValid (840 + j) (by change 840 + j < 1032; omega)
    exact ⟨caller.canonical _ (.inr (.inr yes)), .inr yes⟩
  have count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = ordinaryLength m := by
    rw [show ready.regs.get .rbx = _ from args.context]
    exact args.count
  have code := lengthPlacement ⟨args.text, rules, args.pc, args.live, read, write⟩ count
  have loadedAfter := fragment_keepsOtherText code rules args.text
  have readEffect := lengthRead_effect ready args.live (ordinaryLength m) count
  have store := finalLengthStore_effect (finalLengthReady ready) readEffect.live
  have afterEq : after = finalLengthDone ready := rfl
  have afterPC : after.rip = base + 496#64 + BitVec.ofNat 64 (digestBufferOffset false) := by
    rw [afterEq]
    change (run finalLengthStore (finalLengthReady ready)).rip = _
    rw [store.pc, readEffect.pc, show ready.rip = _ from args.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have keeps (r : GPR) (ra : r ≠ .rax) (rd : r ≠ .rdx) : after.regs.get r = ready.regs.get r :=
    (congrArg (fun u : Cpu => u.regs.get r) afterEq).trans (length_keepsReg ready args.live (ordinaryLength m) count r ra rd)
  have final : FinalDigestInput base s after false :=
    ⟨loadedAfter, afterPC, store.live, (keeps .rsp (by decide) (by decide)).trans args.stack,
      (keeps .rbx (by decide) (by decide)).trans args.context,
      (keeps .r12 (by decide) (by decide)).trans args.buffer⟩
  have placed := ordinaryDigestDispatch caller final
  have native := ordinaryDigestSubcall caller placed (fun p h =>
    (pathKeepsByte (MachineSeedPath.fragment code) p (imageUnwritable caller p h)).trans (args.image p h))
  exact ⟨code, placed, native⟩

end Crypto.SHA512Blocks.X86_64.Caller
