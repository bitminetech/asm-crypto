import Proofs.BlsG1Uncompress.X86CallerRoot

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 hiding Image
open Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)

theorem caller_sign_regions {base : Val} {s t entry : Cpu}
    (sp : t.regs.get .rsp = s.regs.get .rsp - 264#64) (e : AfterCubeEdge .sign base t entry) :
    Region.mk (entry.regs.get .rdi) 48 = regionSlice (callerFrame s) 1152 48 ∧
    Region.mk (entry.regs.get .rsi) 8 = regionSlice (callerFrame s) 1296 8 ∧
    Region.mk (entry.regs.get .rsp - 280#64) 288 = regionSlice (callerFrame s) 816 288 ∧
    Region.mk (entry.regs.get .rsp - 280#64) 280 = regionSlice (callerFrame s) 816 280 ∧
    Region.mk (entry.regs.get .rsp) 8 = regionSlice (callerFrame s) 1096 8 := by
  simp only [e.left, e.right, AfterCubeSite.leftOffset, AfterCubeSite.rightAddress, e.stack, sp, regionSlice]
  repeat (first | constructor | (congr 1; bv_omega))

section
open Crypto.BlsFpSignBit.X86_64.StandardCall
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack)

def signStandardImage (i : Image) : CompleteImage false := .inr (.inr (.inl i))

theorem signStandard_target {base : Val} {s : Cpu} {rights : Authority}
    (res : CallerResources false base rights s) : canonical (afterCubeTarget base .sign) = true := by
  have fits : 0 < Crypto.Keccak256.byteLength (Image.wrapper.bytes) := by decide +kernel
  have h := ((caller_code_authority res (signStandardImage .wrapper)).code 0 fits).1
  change canonical (afterCubeTarget base .sign + 0#64) = true at h
  simpa only [BitVec.add_zero] using h

def callerStandardSign {base : Val} {rights : Authority} {s t entry : Cpu} {events}
    (res : CallerResources false base rights s) (sp : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (e : AfterCubeEdge .sign base t entry)
    (path : LinkedReplay (completeFamily false base) (callerAuthority false base s rights) s events entry)
    (bound : (readLimbs entry.mem (inputRegion entry).base).value < modulus) :
    Invocation (afterCubeTarget base .sign) := by
  let callee := afterCubeTarget base .sign
  let outer := callerAuthority false base s rights
  let inner := scope callee entry
  let code := fun p => ∃ i, (Crypto.BlsFpSignBit.X86_64.StandardCall.imageRegion callee i).Contains p
  let authority := parserAuthority outer inner code
  have geo := caller_sign_regions sp e
  have rin : inputRegion entry = _ := geo.1
  have rout : outputRegion entry = _ := geo.2.1
  have rwide : wideStack entry = _ := geo.2.2.1
  have rstack : ownedStack entry = _ := geo.2.2.2.1
  have rlink : linkageRegion entry = _ := geo.2.2.2.2
  have valid := caller_frame_valid res
  have sliceV (o n : Nat) (h : o + n ≤ 1368) : (regionSlice (callerFrame s) o n).Valid :=
    regionSlice_valid _ _ _ valid h
  have sliceD (o n k m : Nat) (h : o + n ≤ k) (f : k + m ≤ 1368) :
      (regionSlice (callerFrame s) o n).Disjoint (regionSlice (callerFrame s) k m) :=
    regionSlices_disjoint _ _ _ _ _ valid h f
  have co (i : Image) : Crypto.BlsFpSignBit.X86_64.StandardCall.imageRegion callee i =
      imageRegion false base (signStandardImage i) := rfl
  have inputApart : (outputRegion entry).Disjoint (inputRegion entry) := by
    rw [rout, rin]
    exact fun p h => sliceD 1152 48 1296 8 (by decide) (by decide) p h.symm
  refine {
    cpu := entry
    authority := authority
    pc := e.pc
    live := e.live
    images := fun i => caller_image_kept res path (signStandardImage i)
    stackAlign := by
      change (entry.regs.get .rsp).toNat % 16 = 8
      rw [e.stack]
      exact (parser_stage_align res sp).1
    inputAlign := by rw [rin]; exact caller_window_aligned res 1152 (by decide) (by decide)
    outputAlign := by rw [rout]; exact caller_window_aligned res 1296 (by decide) (by decide)
    childConstantAlign := res.image.literalAligned .signChildModulus
    constantAlign := res.image.literalAligned .signModulus
    stackValid := rwide.symm ▸ sliceV 816 288 (by decide)
    imageValid := fun i => (co i).symm ▸ res.image.codeValid (signStandardImage i)
    inputValid := rin.symm ▸ sliceV 1152 48 (by decide)
    outputValid := rout.symm ▸ sliceV 1296 8 (by decide)
    childConstantsValid := res.image.literalValid .signChildModulus
    constantsValid := res.image.literalValid .signModulus
    stackInput := by rw [rwide, rin]; exact sliceD _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [rwide, rout]; exact sliceD _ _ _ _ (by decide) (by decide)
    stackChildConstants := by rw [rwide]; exact caller_literal_disjoint res 816 288 (by decide) .signChildModulus
    stackConstants := by rw [rwide]; exact caller_literal_disjoint res 816 288 (by decide) .signModulus
    stackImages := by
      intro i; rw [rwide, co]; exact caller_code_disjoint res 816 288 (by decide) (signStandardImage i)
    outputImages := by
      intro i; rw [rout, co]; exact caller_code_disjoint res 1296 8 (by decide) (signStandardImage i)
    outputInput := inputApart
    outputChildConstants := by rw [rout]; exact caller_literal_disjoint res 1296 8 (by decide) .signChildModulus
    outputConstants := by rw [rout]; exact caller_literal_disjoint res 1296 8 (by decide) .signModulus
    imageRights := ?_
    codeReadOnly := fun p hx hw => caller_code_readonly res p hx.1 hw.1
    readInput := ?_
    readChildConstants := ?_
    readConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    returnCanonical := ?_
    inputCanonical := bound
    parentModulus := ?_
    modulusImage := ?_
    inverseImage := ?_
    permissions := parser_authority_scoped outer inner code (fun _ h => .inl (.inl h)) }
  · intro i p hit
    have h : linkedCode false base p := ⟨signStandardImage i, co i ▸ hit⟩
    exact ⟨res.canonicalBorrow _ (.inl (.inr (.inr (.inl h)))), ⟨res.executeCode _ h, h⟩, ⟨i, hit⟩⟩
  · intro p hit
    have h := caller_frame_slice_read res 1152 48 (by decide) p (rin ▸ hit)
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inr (.inr ⟨hit, fun o => inputApart p ⟨o, hit⟩⟩))))⟩
  · intro p hit
    have h := caller_literal_read res .signChildModulus p hit
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inl hit)))⟩
  · intro p hit
    have h := caller_literal_read res .signModulus p hit
    exact ⟨h.1, h.2, .inl (.inr (.inl hit))⟩
  · intro p hit
    have h := caller_frame_slice_read res 816 288 (by decide) p (rwide ▸ hit)
    refine ⟨h.1, h.2, ?_⟩
    by_cases own : (ownedStack entry).Contains p
    · exact .inr (.inl own)
    · have atLink : (linkageRegion entry).Contains p := by
        have file := rwide ▸ hit
        rw [rstack] at own
        rw [rlink]
        unfold Region.Contains regionSlice at file own ⊢
        dsimp only at file own ⊢
        have frameBase : (callerFrame s).base.toNat + 1104 < 2 ^ 64 := by
          unfold Region.Valid at valid
          change (callerFrame s).base.toNat + 1368 ≤ 2 ^ 64 at valid
          omega
        have atOff (n : Nat) (fits : n ≤ 1104) :
            ((callerFrame s).base + BitVec.ofNat 64 n).toNat = (callerFrame s).base.toNat + n := by
          rw [BitVec.toNat_add]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
          have nowrap : (callerFrame s).base.toNat + n < 2 ^ 64 := by omega
          exact Nat.mod_eq_of_lt nowrap
        change ((callerFrame s).base + BitVec.ofNat 64 816).toNat ≤ p.toNat ∧ _ at file
        change ¬(((callerFrame s).base + BitVec.ofNat 64 816).toNat ≤ p.toNat ∧ _) at own
        rw [atOff 816 (by decide)] at file own
        change ((callerFrame s).base + BitVec.ofNat 64 1096).toNat ≤ p.toNat ∧
          p.toNat < ((callerFrame s).base + BitVec.ofNat 64 1096).toNat + 8
        rw [atOff 1096 (by decide)]
        omega
      exact .inl (.inr (.inr (.inr (.inl atLink))))
  · intro p hit
    have h := caller_write res p (caller_slice res 816 280 (by decide) p (rstack ▸ hit))
    exact ⟨h.1, h.2, .inl hit⟩
  · intro p hit
    have h := caller_write res p (caller_slice res 1296 8 (by decide) p (rout ▸ hit))
    exact ⟨h.1, h.2, .inr hit⟩
  · change canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true
    rw [e.stack, e.memory, Crypto.X86_64.read64_write64]
    exact caller_wrapper_target res 0x20f (by decide +kernel)
  · rw [native_limbs]
    change Crypto.BlsFpNeg.ARM64.readWords (byteView entry.mem) (linkedLiteral false base .signModulus).base = _
    rw [caller_literal_words res path .signModulus (by change 48 ≤ 56; decide)]
    rfl
  · have h := caller_literal_words res path .signChildModulus (by change 48 ≤ 56; decide)
    unfold Crypto.BlsFpMul.X86_64.StandardCall.modulusWords
    simpa only [Crypto.BlsFpNeg.ARM64.readWords, ← byteView_read64] using h
  · unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change entry.mem.readSize .q ((linkedLiteral false base .signChildModulus).base + 48#64) = _
    exact (caller_literal_word res path .signChildModulus 48 (by change 48 + 8 ≤ 56; decide)).trans
      (res.image.inverse .signChildModulus (by simp))

end

section
open Crypto.BlsFpSignBit.X86_64.ADX
open Crypto.BlsFpCanonical.X86_64.ADX (stack)

def signADXImage (i : Image) : CompleteImage true := .inr (.inr (.inl i))

theorem signADX_target {base : Val} {s : Cpu} {rights : Authority}
    (res : CallerResources true base rights s) : canonical (afterCubeTarget base .sign) = true := by
  have fits : 0 < Crypto.Keccak256.byteLength (Image.wrapper.bytes) := by decide +kernel
  have h := ((caller_code_authority res (signADXImage .wrapper)).code 0 fits).1
  change canonical (afterCubeTarget base .sign + 0#64) = true at h
  simpa only [BitVec.add_zero] using h

def callerADXSign {base : Val} {rights : Authority} {s t entry : Cpu} {events}
    (res : CallerResources true base rights s) (sp : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (e : AfterCubeEdge .sign base t entry)
    (path : LinkedReplay (completeFamily true base) (callerAuthority true base s rights) s events entry)
    (bound : (readLimbs entry.mem (inputRegion entry).base).value < modulus) :
    Invocation (afterCubeTarget base .sign) := by
  let callee := afterCubeTarget base .sign
  let outer := callerAuthority true base s rights
  let inner := scope callee entry
  let code := fun p => ∃ i, (Crypto.BlsFpSignBit.X86_64.ADX.imageRegion callee i).Contains p
  let authority := parserAuthority outer inner code
  have geo := caller_sign_regions sp e
  have rin : inputRegion entry = _ := geo.1
  have rout : outputRegion entry = _ := geo.2.1
  have rwide : wideStack entry = _ := geo.2.2.1
  have rstack : ownedStack entry = _ := geo.2.2.2.1
  have rlink : linkageRegion entry = _ := geo.2.2.2.2
  have valid := caller_frame_valid res
  have sliceV (o n : Nat) (h : o + n ≤ 1368) : (regionSlice (callerFrame s) o n).Valid :=
    regionSlice_valid _ _ _ valid h
  have sliceD (o n k m : Nat) (h : o + n ≤ k) (f : k + m ≤ 1368) :
      (regionSlice (callerFrame s) o n).Disjoint (regionSlice (callerFrame s) k m) :=
    regionSlices_disjoint _ _ _ _ _ valid h f
  have co (i : Image) : Crypto.BlsFpSignBit.X86_64.ADX.imageRegion callee i =
      imageRegion true base (signADXImage i) := rfl
  have inputApart : (outputRegion entry).Disjoint (inputRegion entry) := by
    rw [rout, rin]
    exact fun p h => sliceD 1152 48 1296 8 (by decide) (by decide) p h.symm
  refine {
    cpu := entry
    authority := authority
    pc := e.pc
    live := e.live
    images := fun i => caller_image_kept res path (signADXImage i)
    stackAlign := by
      change (entry.regs.get .rsp).toNat % 16 = 8
      rw [e.stack]
      exact (parser_stage_align res sp).1
    inputAlign := by rw [rin]; exact caller_window_aligned res 1152 (by decide) (by decide)
    outputAlign := by rw [rout]; exact caller_window_aligned res 1296 (by decide) (by decide)
    childConstantAlign := res.image.literalAligned .signChildModulus
    constantAlign := res.image.literalAligned .signModulus
    stackValid := rwide.symm ▸ sliceV 816 288 (by decide)
    imageValid := fun i => (co i).symm ▸ res.image.codeValid (signADXImage i)
    inputValid := rin.symm ▸ sliceV 1152 48 (by decide)
    outputValid := rout.symm ▸ sliceV 1296 8 (by decide)
    childConstantsValid := res.image.literalValid .signChildModulus
    constantsValid := res.image.literalValid .signModulus
    stackInput := by rw [rwide, rin]; exact sliceD _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [rwide, rout]; exact sliceD _ _ _ _ (by decide) (by decide)
    stackChildConstants := by rw [rwide]; exact caller_literal_disjoint res 816 288 (by decide) .signChildModulus
    stackConstants := by rw [rwide]; exact caller_literal_disjoint res 816 288 (by decide) .signModulus
    stackImages := by
      intro i; rw [rwide, co]; exact caller_code_disjoint res 816 288 (by decide) (signADXImage i)
    outputImages := by
      intro i; rw [rout, co]; exact caller_code_disjoint res 1296 8 (by decide) (signADXImage i)
    outputInput := inputApart
    outputChildConstants := by rw [rout]; exact caller_literal_disjoint res 1296 8 (by decide) .signChildModulus
    outputConstants := by rw [rout]; exact caller_literal_disjoint res 1296 8 (by decide) .signModulus
    imageRights := ?_
    codeReadOnly := fun p hx hw => caller_code_readonly res p hx.1 hw.1
    readInput := ?_
    readChildConstants := ?_
    readConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    returnCanonical := ?_
    inputCanonical := bound
    parentModulus := ?_
    modulusImage := ?_
    inverseImage := ?_
    permissions := parser_authority_scoped outer inner code (fun _ h => .inl (.inl h)) }
  · intro i p hit
    have h : linkedCode true base p := ⟨signADXImage i, co i ▸ hit⟩
    exact ⟨res.canonicalBorrow _ (.inl (.inr (.inr (.inl h)))), ⟨res.executeCode _ h, h⟩, ⟨i, hit⟩⟩
  · intro p hit
    have h := caller_frame_slice_read res 1152 48 (by decide) p (rin ▸ hit)
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inr (.inr ⟨hit, fun o => inputApart p ⟨o, hit⟩⟩))))⟩
  · intro p hit
    have h := caller_literal_read res .signChildModulus p hit
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inl hit)))⟩
  · intro p hit
    have h := caller_literal_read res .signModulus p hit
    exact ⟨h.1, h.2, .inl (.inr (.inl hit))⟩
  · intro p hit
    have h := caller_frame_slice_read res 816 288 (by decide) p (rwide ▸ hit)
    refine ⟨h.1, h.2, ?_⟩
    by_cases own : (ownedStack entry).Contains p
    · exact .inr (.inl own)
    · have atLink : (linkageRegion entry).Contains p := by
        have file := rwide ▸ hit
        rw [rstack] at own
        rw [rlink]
        unfold Region.Contains regionSlice at file own ⊢
        dsimp only at file own ⊢
        have frameBase : (callerFrame s).base.toNat + 1104 < 2 ^ 64 := by
          unfold Region.Valid at valid
          change (callerFrame s).base.toNat + 1368 ≤ 2 ^ 64 at valid
          omega
        have atOff (n : Nat) (fits : n ≤ 1104) :
            ((callerFrame s).base + BitVec.ofNat 64 n).toNat = (callerFrame s).base.toNat + n := by
          rw [BitVec.toNat_add]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
          have nowrap : (callerFrame s).base.toNat + n < 2 ^ 64 := by omega
          exact Nat.mod_eq_of_lt nowrap
        change ((callerFrame s).base + BitVec.ofNat 64 816).toNat ≤ p.toNat ∧ _ at file
        change ¬(((callerFrame s).base + BitVec.ofNat 64 816).toNat ≤ p.toNat ∧ _) at own
        rw [atOff 816 (by decide)] at file own
        change ((callerFrame s).base + BitVec.ofNat 64 1096).toNat ≤ p.toNat ∧
          p.toNat < ((callerFrame s).base + BitVec.ofNat 64 1096).toNat + 8
        rw [atOff 1096 (by decide)]
        omega
      exact .inl (.inr (.inr (.inr (.inl atLink))))
  · intro p hit
    have h := caller_write res p (caller_slice res 816 280 (by decide) p (rstack ▸ hit))
    exact ⟨h.1, h.2, .inl hit⟩
  · intro p hit
    have h := caller_write res p (caller_slice res 1296 8 (by decide) p (rout ▸ hit))
    exact ⟨h.1, h.2, .inr hit⟩
  · change canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true
    rw [e.stack, e.memory, Crypto.X86_64.read64_write64]
    exact caller_wrapper_target res 0x20f (by decide +kernel)
  · rw [native_limbs]
    change Crypto.BlsFpNeg.ARM64.readWords (byteView entry.mem) (linkedLiteral true base .signModulus).base = _
    rw [caller_literal_words res path .signModulus (by change 48 ≤ 56; decide)]
    rfl
  · have h := caller_literal_words res path .signChildModulus (by change 48 ≤ 56; decide)
    unfold Crypto.BlsFpMul.X86_64.ADX.modulusWords
    simpa only [Crypto.BlsFpNeg.ARM64.readWords, ← byteView_read64] using h
  · unfold Crypto.BlsFpMul.X86_64.ADX.constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change entry.mem.readSize .q ((linkedLiteral true base .signChildModulus).base + 48#64) = _
    exact (caller_literal_word res path .signChildModulus 48 (by change 48 + 8 ≤ 56; decide)).trans
      (res.image.inverse .signChildModulus (by simp))

end

end Crypto.BlsG1Uncompress.X86_64

