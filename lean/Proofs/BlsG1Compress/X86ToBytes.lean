import Proofs.BlsG1Compress.X86AfterAffine
import Proofs.BlsG1Compress.X86FieldMemory

namespace Crypto.BlsG1Compress.X86_64

local instance ToBytesBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint regionSlice_subset)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.BlsFpMul.X86_64 (readLimbs)

local notation "BytesInv" => Crypto.BlsFpToBytes.X86_64.StandardCall.Invocation
local notation "bytesInput" => Crypto.BlsFpToBytes.X86_64.StandardCall.inputRegion
local notation "bytesOutput" => Crypto.BlsFpToBytes.X86_64.StandardCall.outputRegion
local notation "bytesWide" => Crypto.BlsFpToBytes.X86_64.StandardCall.wideStack
local notation "bytesOwned" => Crypto.BlsFpToBytes.X86_64.StandardCall.ownedStack
local notation "bytesLink" => Crypto.BlsFpToBytes.X86_64.StandardCall.linkageRegion
local notation "bytesScope" => Crypto.BlsFpToBytes.X86_64.StandardCall.scope
local notation "bytesConstants" => Crypto.BlsFpToBytes.X86_64.StandardCall.constantsRegion
local notation "bytesFinished" => Crypto.BlsFpToBytes.X86_64.StandardCall.finished

def toBytesEntry (s : Cpu) := entered .toBytes s

theorem bytes_args {base : Val} (c : Invocation base) {s : Cpu} (a : AfterAffine base c.cpu s) :
    bytesInput (toBytesEntry s) = affineX c.cpu ∧ bytesOutput (toBytesEntry s) = output c.cpu ∧
    stack (toBytesEntry s) = stack c.cpu - 176#64 := by
  have en := enter_effect .toBytes base s a.cursor.pc a.cursor.live (c.childCanonical .toBytes)
  refine ⟨?_, ?_, field_launch c a.cursor⟩
  · change (⟨(entered .toBytes s).regs.get .rdi, 48⟩ : Region) = _
    rw [en.first, affine_x_eq]
    exact congrArg (fun p => (⟨p, 48⟩ : Region)) a.cursor.stack
  · change (⟨(entered .toBytes s).regs.get .rsi, 48⟩ : Region) = _
    rw [en.second]
    exact congrArg (fun p => (⟨p, 48⟩ : Region)) a.cursor.output

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8500000 in
private noncomputable def bytesResources {base : Val} (c : Invocation base) {s : Cpu} (front : AfterAffine base c.cpu s)
    {events : List Event} (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (toBytesEntry s)) :
    { child : BytesInv (Callee.toBytes.base base) // child.cpu = toBytesEntry s ∧
      child.authority = childAuthority c.authority (bytesScope (Callee.toBytes.base base) (toBytesEntry s)) } := by
  let t := toBytesEntry s
  let addr := Callee.toBytes.base base
  have en := enter_effect .toBytes base s front.cursor.pc front.cursor.live (c.childCanonical .toBytes)
  have src := (bytes_args c front).1
  have dst := (bytes_args c front).2.1
  have top := (bytes_args c front).2.2
  have wide : bytesWide t = regionSlice (frame c.cpu) 928 288 := stack_288 _ _ top
  have own : bytesOwned t = regionSlice (frame c.cpu) 928 280 := stack_280 _ _ top
  have link : bytesLink t = nestedLink c.cpu := by
    change (⟨stack t, 8⟩ : Region) = _
    rw [top, nested_link_eq]
  have calleeStack (p : Val) (h : (bytesWide t).Contains p) : (frame c.cpu).Contains p := by
    rw [wide] at h
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 928 + 288 ≤ 1384; decide) p h
  have calleeOwn (p : Val) (h : (bytesOwned t).Contains p) : (frame c.cpu).Contains p := by
    rw [own] at h
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 928 + 280 ≤ 1384; decide) p h
  have srcInside (p : Val) (h : (bytesInput t).Contains p) : (frame c.cpu).Contains p := by
    rw [src] at h
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 1216 + 48 ≤ 1384; decide) p h
  have srcApart (p : Val) (h : (bytesInput t).Contains p) : ¬(bytesOutput t).Contains p := by
    intro out
    exact c.stackOutput p ⟨srcInside p h, dst ▸ out⟩
  have readonly := keeps_readonly c run
  have literal := constants_stable c readonly (affine_entered c).pc
  have literals := to_bytes_multiply base
  have values := fields_valid c front.pointValue
  have source : readLimbs t.mem (bytesInput t).base = readLimbs s.mem (affineX c.cpu).base := by
    rw [src]
    apply limbs_agree _ (regionSlice_valid _ 1216 48 (frame_valid c) (by change 1216 + 48 ≤ 1384; decide))
    intro p hit
    have stackWrite : stack s - 8#64 = (nestedLink c.cpu).base := by
      rw [nested_link_eq, front.cursor.stack, BitVec.sub_sub]
      rfl
    change (entered .toBytes s).mem.read p = s.mem.read p
    rw [en.memory, show s.regs.get .rsp = stack s from rfl, stackWrite]
    apply Crypto.X86_64.MemoryEffect.frame (.write .q (nestedLink c.cpu).base (Callee.toBytes.resume base)) s.mem p
    intro touched
    have inLink : (nestedLink c.cpu).Contains p := by
      obtain ⟨i, width, rfl⟩ := touched
      exact caller_region_contains_offset _ (regionSlice_valid _ 1208 8 (frame_valid c)
        (by change 1208 + 8 ≤ 1384; decide)) _ width
    exact regionSlices_disjoint _ 1208 8 1216 48 (frame_valid c) (by decide)
      (by change 1216 + 48 ≤ 1384; decide) p ⟨inLink, hit⟩
  refine ⟨{
    cpu := t
    authority := childAuthority c.authority (bytesScope addr t)
    pc := en.pc
    live := en.live
    images := fun r => run.keeps_code (c.codeRights (.toBytes r)) (c.loaded (.toBytes r))
    stackAlign := child_stack_aligned c front.cursor
    inputAlign := by rw [src]; exact (workspace_aligned c).1
    outputAlign := by rw [dst]; exact c.alignedOutput
    constantAlign := by rw [bytes_pool]; exact literal.modulusAligned
    stackValid := by rw [wide]; exact regionSlice_valid _ _ _ (frame_valid c) (by change 928 + 288 ≤ 1384; decide)
    imageValid := fun r => c.validCode (.toBytes r)
    inputValid := src.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1216 + 48 ≤ 1384; decide)
    outputValid := dst.symm ▸ c.validOutput
    constantsValid := by rw [bytes_pool]; exact literal.modulusValid
    stackInput := ?_
    stackOutput := fun p h => c.stackOutput p ⟨calleeStack p h.1, dst ▸ h.2⟩
    stackConstants := fun p h => c.noConstantWrite p (.inr (calleeStack p h.1)) (.inr (.inl h.2))
    stackImages := fun r p h => c.noCodeWrite p (.inr (calleeStack p h.1)) ⟨.toBytes r, h.2⟩
    outputImages := fun r p h => c.noCodeWrite p (.inl (dst ▸ h.1)) ⟨.toBytes r, h.2⟩
    outputInput := fun p h => srcApart p h.2 h.1
    outputConstants := fun p h => c.noConstantWrite p (.inl (dst ▸ h.1)) (.inr (.inl h.2))
    imageRights := ?_
    codeReadOnly := fun p exec write => (c.codeRights .wrapper).separate p exec.1 write.1
    readInput := fun p h => ⟨(c.readFrame p (srcInside p h)).1, (c.readFrame p (srcInside p h)).2,
      .inl (.inr (.inr (.inr ⟨h, srcApart p h⟩)))⟩
    readConstants := fun p h => ⟨(c.readConstants p (.inr (.inl h))).1, (c.readConstants p (.inr (.inl h))).2,
      .inl (.inr (.inl h))⟩
    readStack := ?_
    writeStack := fun p h => ⟨(c.writeFrame p (calleeOwn p h)).1, (c.writeFrame p (calleeOwn p h)).2, .inl h⟩
    writeOutput := fun p h => ⟨(c.writeOutput p (dst ▸ h)).1, (c.writeOutput p (dst ▸ h)).2, .inr h⟩
    returnCanonical := ?_
    inputCanonical := by rw [source]; exact values.1
    modulusImage := by rw [literals]; exact literal.modulusValue
    inverseImage := ?_
    permissions := child_scoped _ _ }, rfl, rfl⟩
  · rw [wide, src]
    exact regionSlices_disjoint _ 928 288 1216 48 (frame_valid c) (by decide) (by change 1216 + 48 ≤ 1384; decide)
  · intro r p h
    have valid : (imageRegion base c.cpu (.toBytes r)).Valid := c.validCode (.toBytes r)
    have hit : (imageRegion base c.cpu (.toBytes r)).Contains p := h
    let addr := (imageRegion base c.cpu (.toBytes r)).base
    let i := (p - addr).toNat
    have within : i < (imageRegion base c.cpu (.toBytes r)).bytes := by
      have lo : addr.toNat ≤ p.toNat := hit.1
      have hi : p.toNat < addr.toNat + (imageRegion base c.cpu (.toBytes r)).bytes := hit.2
      have bound := p.isLt
      change (p - addr).toNat < _
      rw [BitVec.toNat_sub]
      have natural : (2^64 - addr.toNat + p.toNat) % 2^64 = p.toNat - addr.toNat := by omega
      rw [natural]
      omega
    have allowed := (c.codeRights (.toBytes r)).code i within
    change canonical (addr + BitVec.ofNat 64 i) = true ∧ c.authority.executable (addr + BitVec.ofNat 64 i) at allowed
    rw [address_reconstruct addr p] at allowed
    exact ⟨allowed.1, allowed.2, .inl (.inl ⟨r, h⟩)⟩
  · intro p h
    have permission := c.readFrame p (calleeStack p h)
    refine ⟨permission.1, permission.2, ?_⟩
    by_cases inside : (bytesOwned t).Contains p
    · exact .inr (.inl inside)
    · apply Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inl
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
  · rw [show t.mem.readSize .q (Crypto.BlsFpCanonical.X86_64.StandardCall.stack t) = Callee.toBytes.resume base from link_read .toBytes c front.cursor]
    exact return_link_canonical .toBytes c
  · rw [literals]
    unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact literal.inverseValue

noncomputable def bytesInvocation {base : Val} (c : Invocation base) {s : Cpu} (front : AfterAffine base c.cpu s)
    {events : List Event} (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (toBytesEntry s)) :
    BytesInv (Callee.toBytes.base base) := (bytesResources c front run).val

theorem bytesInvocation_cpu {base : Val} (c : Invocation base) {s : Cpu} (front : AfterAffine base c.cpu s)
    {events : List Event} (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (toBytesEntry s)) :
    (bytesInvocation c front run).cpu = toBytesEntry s := (bytesResources c front run).property.1

theorem bytesInvocation_authority {base : Val} (c : Invocation base) {s : Cpu} (front : AfterAffine base c.cpu s)
    {events : List Event} (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (toBytesEntry s)) :
    (bytesInvocation c front run).authority = childAuthority c.authority (bytesScope (Callee.toBytes.base base) (toBytesEntry s)) :=
  (bytesResources c front run).property.2

end Crypto.BlsG1Compress.X86_64
