import Proofs.BlsG1Compress.X86AfterBytes

namespace Crypto.BlsG1Compress.X86_64

local instance SignBitBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint regionSlice_subset)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.BlsFpMul.X86_64 (readLimbs)

local notation "SignInv" => Crypto.BlsFpSignBit.X86_64.StandardCall.Invocation
local notation "signInput" => Crypto.BlsFpSignBit.X86_64.StandardCall.inputRegion
local notation "signOutput" => Crypto.BlsFpSignBit.X86_64.StandardCall.outputRegion
local notation "signWide" => Crypto.BlsFpSignBit.X86_64.StandardCall.wideStack
local notation "signOwned" => Crypto.BlsFpSignBit.X86_64.StandardCall.ownedStack
local notation "signLink" => Crypto.BlsFpSignBit.X86_64.StandardCall.linkageRegion
local notation "signScope" => Crypto.BlsFpSignBit.X86_64.StandardCall.scope
local notation "signConstants" => Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion
local notation "signFinished" => Crypto.BlsFpSignBit.X86_64.StandardCall.finished

def signBitEntry (s : Cpu) := entered .signBit s

theorem sign_args {base : Val} (c : Invocation base) {before s : Cpu} (a : AfterBytes base c.cpu before s) :
    signInput (signBitEntry s) = affineY c.cpu ∧ signOutput (signBitEntry s) = signArea c.cpu ∧
    stack (signBitEntry s) = stack c.cpu - 176#64 := by
  have en := enter_effect .signBit base s a.cursor.pc a.cursor.live (c.childCanonical .signBit)
  refine ⟨?_, ?_, field_launch c a.cursor⟩
  · change (⟨(entered .signBit s).regs.get .rdi, 48⟩ : Region) = _
    rw [en.first, affine_y_eq]
    exact congrArg (fun p => (⟨p+48#64, 48⟩ : Region)) a.cursor.stack
  · change (⟨(entered .signBit s).regs.get .rsi, 8⟩ : Region) = _
    rw [en.second, sign_area_eq]
    exact congrArg (fun p => (⟨p+96#64, 8⟩ : Region)) a.cursor.stack

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8500000 in
private noncomputable def signResources {base : Val} (c : Invocation base) {before s : Cpu} (front : AfterBytes base c.cpu before s)
    (canonical : (readLimbs s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    {events : List Event} (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (signBitEntry s)) :
    { child : SignInv (Callee.signBit.base base) // child.cpu = signBitEntry s ∧
      child.authority = childAuthority c.authority (signScope (Callee.signBit.base base) (signBitEntry s)) } := by
  let t := signBitEntry s
  let addr := Callee.signBit.base base
  have en := enter_effect .signBit base s front.cursor.pc front.cursor.live (c.childCanonical .signBit)
  have src := (sign_args c front).1
  have dst := (sign_args c front).2.1
  have top := (sign_args c front).2.2
  have wide : signWide t = regionSlice (frame c.cpu) 928 288 := stack_288 _ _ top
  have own : signOwned t = regionSlice (frame c.cpu) 928 280 := stack_280 _ _ top
  have link : signLink t = nestedLink c.cpu := by
    change (⟨stack t, 8⟩ : Region) = _
    rw [top, nested_link_eq]
  have calleeStack (p : Val) (h : (signWide t).Contains p) : (frame c.cpu).Contains p := by
    rw [wide] at h
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 928 + 288 ≤ 1384; decide) p h
  have calleeOwn (p : Val) (h : (signOwned t).Contains p) : (frame c.cpu).Contains p := by
    rw [own] at h
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 928 + 280 ≤ 1384; decide) p h
  have srcInside (p : Val) (h : (signInput t).Contains p) : (frame c.cpu).Contains p := by
    rw [src] at h
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 1264 + 48 ≤ 1384; decide) p h
  have dstInside (p : Val) (h : (signOutput t).Contains p) : (frame c.cpu).Contains p := by
    rw [dst] at h
    exact regionSlice_inside _ 1312 8 (frame_valid c) (by change 1312 + 8 ≤ 1384; decide) p h
  have srcApart (p : Val) (h : (signInput t).Contains p) : ¬(signOutput t).Contains p := by
    intro out
    rw [src] at h
    rw [dst] at out
    exact regionSlices_disjoint _ 1264 48 1312 8 (frame_valid c) (by decide)
      (by change 1312 + 8 ≤ 1384; decide) p ⟨h, out⟩
  have readonly := keeps_readonly c run
  have literal := constants_stable c readonly (affine_entered c).pc
  have literals : Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase addr) =
      Crypto.BlsFpInverse.X86_64.Standard.multiplyAt false (inverseAddress base) :=
    (sign_bit_multiply base).trans (to_bytes_multiply base)
  have childConstant (p : Val) (h : (Crypto.BlsFpSignBit.X86_64.StandardCall.childConstantsRegion addr).Contains p) :
      constantsMember base c.cpu p := by
    refine Or.inl (Or.inr (Or.inr ?_))
    unfold Crypto.BlsG1Affine.X86_64.inverseBase
    rw [(affine_entered c).pc]
    change (modulusArea base).Contains p
    rw [← sign_pool]
    exact h
  have source : readLimbs t.mem (signInput t).base = readLimbs s.mem (affineY c.cpu).base := by
    rw [src]
    apply limbs_agree _ (regionSlice_valid _ 1264 48 (frame_valid c) (by change 1264 + 48 ≤ 1384; decide))
    intro p hit
    exact call_keeps c .signBit front.cursor p (fun link => regionSlices_disjoint _ 1208 8 1264 48
      (frame_valid c) (by decide) (by change 1264 + 48 ≤ 1384; decide) p ⟨link, hit⟩)
  refine ⟨{
    cpu := t
    authority := childAuthority c.authority (signScope addr t)
    pc := en.pc
    live := en.live
    images := fun r => run.keeps_code (c.codeRights (.signBit r)) (c.loaded (.signBit r))
    stackAlign := child_stack_aligned c front.cursor
    inputAlign := by rw [src]; exact (workspace_aligned c).2.1
    outputAlign := by rw [dst]; exact (workspace_aligned c).2.2
    childConstantAlign := by rw [sign_pool]; exact literal.modulusAligned
    constantAlign := c.signAligned
    stackValid := by rw [wide]; exact regionSlice_valid _ _ _ (frame_valid c) (by change 928 + 288 ≤ 1384; decide)
    imageValid := fun r => c.validCode (.signBit r)
    inputValid := src.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1264 + 48 ≤ 1384; decide)
    outputValid := dst.symm ▸ regionSlice_valid _ 1312 8 (frame_valid c) (by change 1312 + 8 ≤ 1384; decide)
    childConstantsValid := by rw [sign_pool]; exact literal.modulusValid
    constantsValid := c.signValid
    stackInput := ?_
    stackOutput := ?_
    stackChildConstants := fun p h => c.noConstantWrite p (.inr (calleeStack p h.1)) (childConstant p h.2)
    stackConstants := fun p h => c.noConstantWrite p (.inr (calleeStack p h.1)) (.inr (.inr h.2))
    stackImages := fun r p h => c.noCodeWrite p (.inr (calleeStack p h.1)) ⟨.signBit r, h.2⟩
    outputImages := fun r p h => c.noCodeWrite p (.inr (dstInside p h.1)) ⟨.signBit r, h.2⟩
    outputInput := fun p h => srcApart p h.2 h.1
    outputChildConstants := fun p h => c.noConstantWrite p (.inr (dstInside p h.1)) (childConstant p h.2)
    outputConstants := fun p h => c.noConstantWrite p (.inr (dstInside p h.1)) (.inr (.inr h.2))
    imageRights := ?_
    codeReadOnly := fun p exec write => (c.codeRights .wrapper).separate p exec.1 write.1
    readInput := fun p h => ⟨(c.readFrame p (srcInside p h)).1, (c.readFrame p (srcInside p h)).2,
      .inl (.inr (.inr (.inr (.inr ⟨h, srcApart p h⟩))))⟩
    readChildConstants := fun p h =>
      have allowed := c.readConstants p (childConstant p h)
      ⟨allowed.1, allowed.2, .inl (.inr (.inr (.inl h)))⟩
    readConstants := fun p h => ⟨(c.readConstants p (.inr (.inr h))).1, (c.readConstants p (.inr (.inr h))).2,
      .inl (.inr (.inl h))⟩
    readStack := ?_
    writeStack := fun p h => ⟨(c.writeFrame p (calleeOwn p h)).1, (c.writeFrame p (calleeOwn p h)).2, .inl h⟩
    writeOutput := fun p h => ⟨(c.writeFrame p (dstInside p h)).1, (c.writeFrame p (dstInside p h)).2, .inr h⟩
    returnCanonical := ?_
    inputCanonical := by rw [source]; exact canonical
    parentModulus := ?_
    modulusImage := by rw [literals]; exact literal.modulusValue
    inverseImage := ?_
    permissions := child_scoped _ _ }, rfl, rfl⟩
  · rw [wide, src]
    exact regionSlices_disjoint _ 928 288 1264 48 (frame_valid c) (by decide) (by change 1264 + 48 ≤ 1384; decide)
  · rw [wide, dst]
    exact regionSlices_disjoint _ 928 288 1312 8 (frame_valid c) (by decide) (by change 1312 + 8 ≤ 1384; decide)
  · intro r p h
    have valid : (imageRegion base c.cpu (.signBit r)).Valid := c.validCode (.signBit r)
    have hit : (imageRegion base c.cpu (.signBit r)).Contains p := h
    let addr := (imageRegion base c.cpu (.signBit r)).base
    let i := (p - addr).toNat
    have within : i < (imageRegion base c.cpu (.signBit r)).bytes := by
      have lo : addr.toNat ≤ p.toNat := hit.1
      have hi : p.toNat < addr.toNat + (imageRegion base c.cpu (.signBit r)).bytes := hit.2
      have bound := p.isLt
      change (p - addr).toNat < _
      rw [BitVec.toNat_sub]
      have natural : (2^64 - addr.toNat + p.toNat) % 2^64 = p.toNat - addr.toNat := by omega
      rw [natural]
      omega
    have allowed := (c.codeRights (.signBit r)).code i within
    change X86.canonical (addr + BitVec.ofNat 64 i) = true ∧ c.authority.executable (addr + BitVec.ofNat 64 i) at allowed
    rw [address_reconstruct addr p] at allowed
    exact ⟨allowed.1, allowed.2, .inl (.inl ⟨r, h⟩)⟩
  · intro p h
    have permission := c.readFrame p (calleeStack p h)
    refine ⟨permission.1, permission.2, ?_⟩
    by_cases inside : (signOwned t).Contains p
    · exact .inr (.inl inside)
    · apply Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
      rw [wide] at h
      rw [own] at inside
      rw [link]
      change (regionSlice (frame c.cpu) 1208 8).Contains p
      have bounds := frame_valid c
      have belongs := h
      have exclude := inside
      change (frame c.cpu).base.toNat + 1384 ≤ 2^64 at bounds
      unfold Region.Contains regionSlice at belongs exclude ⊢
      have fitLow : (frame c.cpu).base.toNat + 928 < 2^64 := by omega
      have fitLink : (frame c.cpu).base.toNat + 1208 < 2^64 := by omega
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        Nat.mod_eq_of_lt (by simpa only [Nat.reducePow] using fitLow),
        Nat.mod_eq_of_lt (by simpa only [Nat.reducePow] using fitLink)] at belongs exclude ⊢
      omega
  · rw [show t.mem.readSize .q (Crypto.BlsFpCanonical.X86_64.StandardCall.stack t) = Callee.signBit.resume base from link_read .signBit c front.cursor]
    exact return_link_canonical .signBit c
  · change readLimbs t.mem (signConstants addr).base = _
    rw [← c.signModulus]
    have extent := c.signValid
    change (signConstants addr).base.toNat + 56 ≤ 2^64 at extent
    apply limbs_agree _ (show (⟨(signConstants addr).base, 48⟩ : Region).Valid by
      change (signConstants addr).base.toNat + 48 ≤ 2^64
      omega)
    intro p h
    have hit : (signConstants addr).Contains p :=
      ⟨h.1, by have hi := h.2; change p.toNat < (signConstants addr).base.toNat + 48 at hi; change p.toNat < (signConstants addr).base.toNat + 56; omega⟩
    exact readonly.constants p (.inr (.inr hit))
  · rw [literals]
    unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact literal.inverseValue

noncomputable def signInvocation {base : Val} (c : Invocation base) {before s : Cpu} (front : AfterBytes base c.cpu before s)
    (canonical : (readLimbs s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    {events : List Event} (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (signBitEntry s)) :
    SignInv (Callee.signBit.base base) := (signResources c front canonical run).val

theorem signInvocation_cpu {base : Val} (c : Invocation base) {before s : Cpu} (front : AfterBytes base c.cpu before s)
    (canonical : (readLimbs s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    {events : List Event} (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (signBitEntry s)) :
    (signInvocation c front canonical run).cpu = signBitEntry s := (signResources c front canonical run).property.1

theorem signInvocation_authority {base : Val} (c : Invocation base) {before s : Cpu} (front : AfterBytes base c.cpu before s)
    (canonical : (readLimbs s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    {events : List Event} (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (signBitEntry s)) :
    (signInvocation c front canonical run).authority = childAuthority c.authority (signScope (Callee.signBit.base base) (signBitEntry s)) :=
  (signResources c front canonical run).property.2

end Crypto.BlsG1Compress.X86_64
