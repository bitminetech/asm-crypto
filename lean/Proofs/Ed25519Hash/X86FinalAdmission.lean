import Proofs.Ed25519Hash.X86FinalGeometry

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.SHA512Final.X86_64 (context stack saved returnSlot digest blockImage scope ReturnEntry BlocksAuthority)
open Crypto.SHA512Blocks.X86_64.Caller (AuthorityFlows)
open Crypto.SHA512Update.ARM64 (readInput)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def finalRights (base : Val) (child : Cpu) (rights : Authority) : Authority where
  readable p := rights.readable p ∧ (scope base child).protected p
  writable p := rights.writable p ∧ (scope base child).exclusive p
  executable p := rights.executable p ∧ (blockImage base).Contains p

theorem finalFlows (base : Val) (child : Cpu) (rights : Authority) :
    AuthorityFlows (finalRights base child rights) rights :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem finalAdmission {profile base rights s stage value words}
    (c : StreamingMemory profile base rights s words) (m : FinalMemory profile base rights s)
    (h : StreamStage profile base s .final stage value)
    (called : Called profile base .final stage (HashCall.final.entry profile stage)) :
    let child := HashCall.final.entry profile stage
    let dest := finalBase profile base
    ReturnEntry dest (finalRights dest child rights) child value ∧
      BlocksAuthority dest (finalRights dest child rights) child := by
  intro child dest
  let ready := finalReady c m h
  have geo := final_geometry h ready called
  let frame := openingFrame s
  let sha := shaRegion profile base
  have stackInside (o n : Nat) (fits : o + n ≤ 1104) := regionSlice_inside frame o n ready.frame fits
  have ctxInside p (hit : (context child).Contains p) : frame.Contains p :=
    stackInside 776 200 (by decide) p (geo.ctx ▸ hit)
  have stkInside p (hit : (stack child).Contains p) : frame.Contains p :=
    stackInside 8 760 (by decide) p (geo.stack ▸ hit)
  have linkInside p (hit : (returnSlot child).Contains p) : frame.Contains p :=
    stackInside 768 8 (by decide) p (geo.link ▸ hit)
  have imageInside p (hit : (blockImage dest).Contains p) : sha.Contains p :=
    regionSlice_inside _ 496 2064 c.initLink.imageValid (by decide : 496 + 2064 ≤ 2624) p (geo.image ▸ hit)
  have apartImage (r : Region) (sub : ∀ p, r.Contains p → frame.Contains p) : r.Disjoint (blockImage dest) :=
    fun p hit => c.initLink.stackCode p ⟨sub p hit.1, imageInside p hit.2⟩
  have apartDigest (r : Region) (sub : ∀ p, r.Contains p → frame.Contains p) : (digest child).Disjoint r :=
    fun p hit => m.outputFrame p ⟨geo.digest ▸ hit.1, sub p hit.2⟩
  have keep p (inside : sha.Contains p) : child.mem.read p = s.mem.read p := by
    have outside : ¬ frame.Contains p := fun hit => c.initLink.stackCode p ⟨hit, inside⟩
    exact (ready.outside p (fun hit => outside (stackInside 768 8 (by decide) p hit))).trans (h.outside p outside)
  have code := c.updateImage.kept keep
  have finalChild : loaded final dest child := by
    refine loaded_kept c.initLink.imageValid (offset := 496) rfl ?_ m.finalText keep
    change 496 + Crypto.Keccak256.byteLength final ≤ 2624
    decide +kernel
  have wx : ∀ p, (blockImage dest).Contains p → ¬(finalRights dest child rights).writable p := by
    intro p text write
    rcases write.2 with ctx | dig | stk
    · exact apartImage _ ctxInside p ⟨ctx, text⟩
    · exact m.outputCode p ⟨geo.digest ▸ dig, imageInside p text⟩
    · exact apartImage _ stkInside p ⟨stk, text⟩
  have ctxRead p (hit : (context child).Contains p) :
      canonical p = true ∧ (finalRights dest child rights).readable p :=
    ⟨(c.stackRead p (ctxInside p hit)).1, (c.stackRead p (ctxInside p hit)).2, .inr (.inl hit)⟩
  have ctxWrite p (hit : (context child).Contains p) :
      canonical p = true ∧ (finalRights dest child rights).writable p :=
    ⟨(c.stackWrite p (ctxInside p hit)).1, (c.stackWrite p (ctxInside p hit)).2, .inl hit⟩
  have regC : child.regs.get .rdi = s.regs.get .rsp - 328#64 :=
    (HashCall.final.child_effect stage ready.live ready.edge).2.1.trans h.stack
  have regS : child.regs.get .rsp = s.regs.get .rsp - 336#64 := by
    rw [show child.regs.get .rsp = _ from called.stack, h.stack, BitVec.sub_sub]
    rfl
  have space := c.stackSpace
  have align := c.initLink.stackAlign
  have codeValid : (blockImage dest).Valid := by
    rw [geo.image]
    exact regionSlice_valid _ 496 2064 c.initLink.imageValid (by decide : 496 + 2064 ≤ 2624)
  have finalCode : Crypto.Poly1305.X86_64.CodeAuthority final dest (finalRights dest child rights) := by
    have inside (i : Nat) (fit : i < Crypto.Keccak256.byteLength final) :
        (blockImage dest).Contains (dest + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ codeValid i (by
        have width : Crypto.Keccak256.byteLength final ≤ 2064 := by decide +kernel
        change i < 2064
        omega)
    exact ⟨fun i fit => ⟨(code.readable _ (imageInside _ (inside i fit))).1, m.finalExec i fit, inside i fit⟩,
      fun p h => wx p h.2⟩
  have blockAddress : dest + 288#64 = updateBase profile base + 608#64 := by
    change shaBase profile base + 496#64 + 288#64 = shaBase profile base + 176#64 + 608#64
    exact (BitVec.add_assoc (shaBase profile base) 496#64 288#64).trans
      (BitVec.add_assoc (shaBase profile base) 176#64 608#64).symm
  refine ⟨{
    pc := called.pc, live := called.live, text := finalChild, code := finalCode,
    contextValid := ?_, contextRead := ctxRead, contextWrite := ctxWrite, stackValid := ?_, savedValid := ?_,
    stackWrite := fun p hit => ⟨(c.stackWrite p (stkInside p hit)).1, (c.stackWrite p (stkInside p hit)).2,
      .inr (.inr hit)⟩,
    savedContext := ?_, count := ?_,
    imageValid := codeValid, stateImage := apartImage _ ctxInside, frameImage := apartImage _ stkInside,
    stateStack := ?_, stateAlign := ?_, stackAlign := ?_,
    canonicalContext := fun p h => (ctxRead p h).1, canonicalStack := fun p h => (c.stackRead p (stkInside p h)).1,
    canonicalImage := fun p h => (code.readable p (imageInside p h)).1, stackABI := ?_,
    stackAvailable := ?_, imageImmutable := wx, blocks := ?_, table := ?_,
    digestValid := geo.digest.symm ▸ m.outputValid,
    digestWrite := fun p h => ⟨(m.outputWrite p (geo.digest ▸ h)).1, (m.outputWrite p (geo.digest ▸ h)).2, .inr (.inl h)⟩,
    digestContext := apartDigest _ ctxInside, digestStack := apartDigest _ stkInside,
    digestImage := fun p h => m.outputCode p ⟨geo.digest ▸ h.1, imageInside p h.2⟩,
    returnValid := ?_,
    returnRead := fun p h => ⟨(c.stackRead p (linkInside p h)).1, (c.stackRead p (linkInside p h)).2, .inl (.inr h)⟩,
    returnContext := ?_,
    returnDigest := fun p h => apartDigest _ linkInside p ⟨h.2, h.1⟩,
    returnCanonical := called.returnWord ▸ ready.returnCanonical,
    stackRead := fun p h => ⟨(c.stackRead p (stkInside p h)).1, (c.stackRead p (stkInside p h)).2, .inr (.inr (.inr h))⟩ }, ?_⟩
  · rw [geo.ctx]; exact regionSlice_valid _ 776 200 ready.frame (by decide : 776 + 200 ≤ 1104)
  · rw [geo.stack]; exact regionSlice_valid _ 8 760 ready.frame (by decide : 8 + 760 ≤ 1104)
  · rw [geo.saved]; exact regionSlice_valid _ 720 48 ready.frame (by decide : 720 + 48 ≤ 1104)
  · rw [geo.ctx, geo.saved]
    intro p hit
    exact regionSlices_disjoint _ 720 48 776 200 ready.frame (by decide) (by decide : 776 + 200 ≤ 1104) p ⟨hit.2, hit.1⟩
  · rw [byteView_read64]
    exact congrArg Crypto.Reference.SHA512Final.Input.count (h.childInput ready)
  · rw [geo.ctx, geo.stack]
    intro p hit
    exact regionSlices_disjoint _ 8 760 776 200 ready.frame (by decide) (by decide : 776 + 200 ≤ 1104) p ⟨hit.2, hit.1⟩
  · rw [regC, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 328 ≤ _; omega)]
    change ((s.regs.get .rsp).toNat - 328) % 8 = 0
    omega
  · rw [regS, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 336 ≤ _; omega)]
    change ((s.regs.get .rsp).toNat - 336) % 8 = 0
    omega
  · rw [regS, show s.regs.get .rsp - 336#64 + 8#64 = s.regs.get .rsp - 328#64 by bv_omega,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 328 ≤ _; omega)]
    change ((s.regs.get .rsp).toNat - 328) % 16 = 0
    omega
  · rw [regS, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 336 ≤ _; omega)]
    change 760 ≤ (s.regs.get .rsp).toNat - 336
    omega
  · rw [blockAddress]; exact code.blockBytes
  · intro i
    have loc : dest + 1424#64 = updateBase profile base + 1744#64 := by
      change shaBase profile base + 496#64 + 1424#64 = shaBase profile base + 176#64 + 1744#64
      exact (BitVec.add_assoc (shaBase profile base) 496#64 1424#64).trans
        (BitVec.add_assoc (shaBase profile base) 176#64 1744#64).symm
    rw [loc]; exact code.table i
  · rw [geo.link]; exact regionSlice_valid _ 768 8 ready.frame (by decide : 768 + 8 ≤ 1104)
  · rw [geo.link, geo.ctx]
    exact regionSlices_disjoint _ 768 8 776 200 ready.frame (by decide) (by decide : 776 + 200 ≤ 1104)
  · refine ⟨fun p hit => ⟨(code.readable p (imageInside p hit)).2, .inl (.inl hit)⟩, ?_⟩
    intro p hit
    refine ⟨code.blockExec p ?_, ?_⟩
    · change (⟨updateBase profile base + 608#64, 1135⟩ : Region).Contains p
      rw [← blockAddress]
      exact hit
    · exact regionSlice_inside _ 288 1135 codeValid (by decide : 288 + 1135 ≤ 2064) p hit

end Crypto.Ed25519.Hash.X86_64
