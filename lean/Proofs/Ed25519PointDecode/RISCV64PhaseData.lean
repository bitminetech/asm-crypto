import Proofs.Ed25519PointDecode.RISCV64Data

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (dataEvents)
open Crypto.Ed25519.PointEncode.ARM64 (slice_inside)
open Crypto.Ed25519.PointEncode.RISCV64 (areaAccess heldField)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open EthLib.Base.ByteOrder (toLE)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)


theorem DecoderGeometry.mappedFrameReads {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (sp : state.reg 2#5 = (frameArea s).base) (offsets : List Nat)
    (layout : ∀ k ∈ offsets, k + 8 ≤ 464 ∧ k % 8 = 0) (a : Access)
    (present : a ∈ offsets.map (fun k => Access.read (state.reg 2#5 + BitVec.ofNat 64 k) .double)) :
    a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  obtain ⟨i, hit, rfl⟩ := List.mem_map.mp present
  have h := layout i hit
  rw [sp]
  apply readGrant state (frameArea s) c.frameRAM c.frameAlignment _ i h.1 h.2
  intro p here
  apply read
  have inside : (storageArea s).Contains p := by
    rw [frameInStorage] at here
    exact slice_inside c.stack.ram.noWrap (by change 272 + 464 ≤ 736; decide) (by decide) p here
  exact (areaAccess c.stack p inside).1

theorem DecoderGeometry.firstData {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (sp : state.reg 2#5 = (frameArea s).base) :
    ∀ a ∈ dataEvents firstCheck state, a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [firstCheckData]
  apply c.mappedFrameReads read sp _ _
  intro k member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h <;> subst k <;> decide

theorem DecoderGeometry.secondData {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (sp : state.reg 2#5 = (frameArea s).base) :
    ∀ a ∈ dataEvents secondCheck state, a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [secondCheckData]
  apply c.mappedFrameReads read sp _ _
  intro k member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h <;> subst k <;> decide

theorem DecoderGeometry.nonzeroData {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (sp : state.reg 2#5 = (frameArea s).base) :
    ∀ a ∈ dataEvents checkNonzero state, a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [nonzeroCheckData]
  apply c.mappedFrameReads read sp _ _
  intro k member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h <;> subst k <;> decide

theorem DecoderGeometry.parityData {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (sp : state.reg 2#5 = (frameArea s).base) :
    ∀ a ∈ dataEvents checkParity state, a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [parityCheckData]
  apply c.mappedFrameReads read sp _ _
  intro k member
  rw [List.mem_singleton] at member
  subst k
  decide

theorem DecoderGeometry.outputPlacement {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (perm : ∀ p, state.mem.perm p = s.mem.perm p)
    (sp : state.reg 2#5 = (frameArea s).base) (out : state.reg 8#5 = s.reg 11#5) :
    OutputPlacement base state := by
  have result : resultArea state = callOutput s := congrArg (fun p => (⟨p, 128⟩ : Region)) out
  exact {
    valid := result.symm ▸ c.output.noWrap
    aligned := out.symm ▸ c.outputAligned
    writable := fun p h => (allPerm_eq_of_perm perm _ p 1).trans (c.outputWrite p (result ▸ h))
    stack := fun p h => c.stackOutput p ⟨(by
      have localFrame := h.1
      rw [workingFrame sp] at localFrame
      exact slice_inside c.stack.ram.noWrap (by change 272 + 352 ≤ 736; decide) (by decide) p localFrame),
      result ▸ h.2⟩
    scratch := fun p h => c.stackOutput p ⟨(by
      have nested := h.1
      rw [powerStorage sp] at nested
      exact slice_inside c.stack.ram.noWrap (by change 0 + 272 ≤ 736; decide) (by decide) p nested),
      result ▸ h.2⟩
    code := fun p h => c.outputCode _ (by simp [linkedAreas]) p ⟨result ▸ h.1, h.2⟩ }


theorem DecoderGeometry.outputData {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (perm : ∀ p, state.mem.perm p = s.mem.perm p)
    (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (sp : state.reg 2#5 = (frameArea s).base) (out : state.reg 8#5 = s.reg 11#5) :
    ∀ a ∈ dataEvents outputCoordinates state, a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  have readAt (k : Nat) (fit : k + 8 ≤ 464) (aligned : k % 8 = 0) :
      let a := Access.read (state.reg 2#5 + BitVec.ofNat 64 k) .double
      a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    dsimp only
    apply c.mappedFrameReads read sp [k] _ _ (by simp)
    intro i member
    rw [List.mem_singleton] at member
    exact member.symm ▸ ⟨fit, aligned⟩
  have writeAt (k : Nat) (fit : k + 8 ≤ 128) (aligned : k % 8 = 0) :
      let a := Access.write (state.reg 8#5 + BitVec.ofNat 64 k) .double
      a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    dsimp only
    rw [out]
    exact writeGrant state (callOutput s) c.output c.outputAligned
      (fun p h => (allPerm_eq_of_perm perm _ p 1).trans (c.outputWrite p h)) k fit aligned
  rw [outputCoordinatesData]
  intro a present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst a
  · exact readAt 96 (by decide) (by decide)
  · exact writeAt 0 (by decide) (by decide)
  · exact readAt 104 (by decide) (by decide)
  · exact writeAt 8 (by decide) (by decide)
  · exact readAt 112 (by decide) (by decide)
  · exact writeAt 16 (by decide) (by decide)
  · exact readAt 120 (by decide) (by decide)
  · exact writeAt 24 (by decide) (by decide)
  · exact readAt 0 (by decide) (by decide)
  · exact writeAt 32 (by decide) (by decide)
  · exact readAt 8 (by decide) (by decide)
  · exact writeAt 40 (by decide) (by decide)
  · exact readAt 16 (by decide) (by decide)
  · exact writeAt 48 (by decide) (by decide)
  · exact readAt 24 (by decide) (by decide)
  · exact writeAt 56 (by decide) (by decide)
  · exact writeAt 64 (by decide) (by decide)
  · exact writeAt 72 (by decide) (by decide)
  · exact writeAt 80 (by decide) (by decide)
  · exact writeAt 88 (by decide) (by decide)

theorem DecoderGeometry.initialLiterals {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) (invocation : RangeInvocation base root s) :
    ∀ offset, SourceSlot (.literal offset) →
      fieldAt (initializedEntry s) (base + BitVec.ofNat 64 offset) = literalValue fieldOperations offset := by
  intro off fit
  change fieldAt (initializedEntry s) (literalArea base off).base = _
  rw [← c.exactLiterals off fit]
  apply heldField (c.literals off fit).noWrap rfl
  intro p inLiteral
  have outside : ¬(storageArea s).Contains p :=
    fun h => c.stackLiteral off fit p ⟨h, inLiteral⟩
  have locals : ¬(⟨(frameArea s).base, 352⟩ : Region).Contains p := by
    intro h
    apply outside
    rw [frameInStorage] at h
    exact slice_inside c.stack.ram.noWrap (by change 272 + 352 ≤ 736; decide) (by decide) p h
  have save : ¬(saveArea s).Contains p := by
    intro h
    apply outside
    rw [saveInStorage] at h
    exact slice_inside c.stack.ram.noWrap (by change 624 + 104 ≤ 736; decide) (by decide) p h
  exact (initializedEntry_spill_frame invocation.frameFits invocation.inputFits invocation.frameInput p locals).trans
    (savedFrame_outside invocation.frameFits save)

set_option maxHeartbeats 2000000 in
theorem DecoderGeometry.candidate {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) (pc : s.pc = base)
    (validEncoding : canonicalInteger s % 2^255 < PointEncode.prime) :
    ∃ out events, BorrowedSailTrace root.protected s events out ∧ events.length ≤ 18 * fieldStageBound + 96 ∧
      PrefixContext base root out ∧ out.pc = base + 292#64 ∧ out.reg 2#5 = (frameArea s).base ∧
      out.reg 8#5 = s.reg 11#5 ∧ (out.reg 9#5).toNat = canonicalInteger s / 2^255 ∧
      CandidateValues out (toLE 32 (canonicalInteger s % 2^255)) ∧
      (∀ p, ¬(storageArea s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      (∀ p, (saveArea s).Contains p → out.mem.cells p = (savedFrame s).mem.cells p) ∧
      CandidateTrace base s events := by
  let invocation := c.rangeInvocation pc
  obtain ⟨out, events, trace, count, context, atCheck, sp, writes, sign, values, keeps, observed⟩ :=
    originalCandidateSail invocation validEncoding c.initData (fun _ => c.fromEntry) (c.initialLiterals invocation)
  obtain ⟨pointer, signValue⟩ := initializedEntryABI invocation.frameFits invocation.inputFits invocation.frameInput
  have bootSP := (originalInitSail invocation validEncoding c.initData).elim fun _ h => h.2.2.2.1
  refine ⟨out, events, trace, count, context, atCheck, sp, writes.trans pointer,
    (congrArg BitVec.toNat sign).trans signValue, values, ?_, ?_, observed⟩
  · intro p outside
    have localFrame : ¬(⟨(frameArea s).base, 352⟩ : Region).Contains p := by
      intro h
      apply outside
      rw [frameInStorage] at h
      exact slice_inside c.stack.ram.noWrap (by change 272 + 352 ≤ 736; decide) (by decide) p h
    have nested : ¬(powerScratch (initializedEntry s)).Contains p := by
      rw [powerStorage bootSP]
      exact fun h => outside (slice_inside c.stack.ram.noWrap
        (by change 0 + 272 ≤ 736; decide) (by decide) p h)
    have saves : ¬(saveArea s).Contains p := by
      rw [saveInStorage]
      exact fun h => outside (slice_inside c.stack.ram.noWrap
        (by change 624 + 104 ≤ 736; decide) (by decide) p h)
    exact (keeps p localFrame nested).trans (savedFrame_outside invocation.frameFits saves)
  · intro p saved
    exact keeps p (c.savedOutsideLocals saved) (c.savedOutsideNested bootSP saved)

end Crypto.Ed25519.PointDecode.RISCV64
