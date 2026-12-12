import Proofs.Ed25519Hash.X86UpdateGeometry

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Update.X86_64 (CallerGrants updateScope codeRegion frameRegion contextRegion linkRegion descriptorRegion)
open Crypto.SHA512Block.X86_64 (SeedCallPlacement blockImage)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512CallerRebindImage.X86_64 (update)

structure UpdateCode (profile : LinkProfile) (base : Val) (rights : Authority) (child : Cpu) : Prop where
  imageValid : (shaRegion profile base).Valid
  readable : ∀ p, (shaRegion profile base).Contains p → canonical p = true ∧ rights.readable p
  updateExec : ∀ p, (regionSlice (codeRegion (updateBase profile base)) 0 305).Contains p → rights.executable p
  blockExec : ∀ p, (regionSlice (codeRegion (updateBase profile base)) 608 1135).Contains p → rights.executable p
  updateBytes : loaded update (updateBase profile base) child
  blockBytes : loaded blockImage (updateBase profile base + 608#64) child
  table : ∀ i : Fin 80, child.mem.readSize .q (updateBase profile base + 1744#64 + wordOffset i.val) = roundConstant i

structure UpdateData (profile : LinkProfile) (base : Val) (rights : Authority) (s child : Cpu)
    (desc : Val) (message : ByteList) (extent : Nat) : Prop where
  frameValid : (openingFrame s).Valid
  stackSpace : 1104 ≤ (s.regs.get .rsp).toNat
  stackAlign : (s.regs.get .rsp).toNat % 16 = 8
  frameRead : ∀ p, (openingFrame s).Contains p → canonical p = true ∧ rights.readable p
  frameWrite : ∀ p, (openingFrame s).Contains p → rights.writable p
  frameCode : (openingFrame s).Disjoint (shaRegion profile base)
  descValid : (⟨desc, extent⟩ : Region).Valid
  descAlign : desc.toNat % 8 = 0
  descRead : ∀ p, (⟨desc, extent⟩ : Region).Contains p → canonical p = true ∧ rights.readable p
  descSeparate : (regionSlice (openingFrame s) 0 768).Disjoint ⟨desc, extent⟩ ∧
    (regionSlice (openingFrame s) 776 200).Disjoint ⟨desc, extent⟩
  extentFits : extent < 2^64
  fits : message.size ≤ extent
  layout : message.WellFormed
  encoded : EncodedByteList (byteView child.mem) desc message

theorem UpdateSite.admit {profile base rights s stage site desc message extent}
    (siteView : UpdateSite s stage site desc)
    (edge : SeedCallPlacement (image profile).toList base rights
      (run site.arguments stage) site.offset (site.displacement profile))
    (call : Called profile base site stage (site.entry profile stage))
    (data : UpdateData profile base rights s (site.entry profile stage) desc message extent)
    (code : UpdateCode profile base rights (site.entry profile stage))
    (returnPC : canonical (base + BitVec.ofNat 64 (site.offset + 5)) = true) :
    CallerGrants (updateBase profile base) rights (site.entry profile stage) message extent := by
  let child := site.entry profile stage
  have geo := siteView.geometry (extent := extent) edge call
  have inside (o n : Nat) (fits : o + n ≤ 1104) :=
    regionSlice_inside (openingFrame s) o n data.frameValid fits
  have inContext p (hit : (contextRegion child).Contains p) : (openingFrame s).Contains p :=
    inside 776 200 (by decide) p (geo.context ▸ hit)
  have inFrame p (hit : (frameRegion child).Contains p) : (openingFrame s).Contains p :=
    inside 0 768 (by decide) p (geo.frame ▸ hit)
  have inLink p (hit : (linkRegion child).Contains p) : (openingFrame s).Contains p :=
    inside 768 8 (by decide) p (geo.link ▸ hit)
  have inText p (hit : (codeRegion (updateBase profile base)).Contains p) :
      (shaRegion profile base).Contains p :=
    regionSlice_inside _ 176 2384 code.imageValid (by decide : 176 + 2384 ≤ 2624) p (geo.code ▸ hit)
  have regD : child.regs.get .rsi = desc := congrArg Region.base geo.descriptor
  have regC : child.regs.get .rdi = s.regs.get .rsp - 328#64 :=
    (site.child_effect stage siteView.live edge).2.1.trans siteView.stack
  have regS : child.regs.get .rsp = s.regs.get .rsp - 336#64 := by
    rw [show child.regs.get .rsp = _ from call.stack, siteView.stack, BitVec.sub_sub]
    rfl
  refine {
    pc := ?_, live := call.live, stackABI := ?_, stackSpace := ?_,
    contextAligned := ?_, descriptorAligned := regD.symm ▸ data.descAlign,
    frameValid := ?_, contextValid := ?_, descriptorValid := geo.descriptor.symm ▸ data.descValid,
    linkValid := ?_, extentFits := data.extentFits, codeValid := ?_, messageFits := data.fits,
    layout := data.layout, encoded := regD.symm ▸ data.encoded,
    contextFrame := ?_, contextDescriptor := ?_, contextLink := ?_,
    contextCode := fun p hit => data.frameCode p ⟨inContext p hit.1, inText p hit.2⟩,
    frameDescriptor := ?_, frameLink := ?_,
    frameCode := fun p hit => data.frameCode p ⟨inFrame p hit.1, inText p hit.2⟩,
    canonicalRegion := ?_,
    contextRead := fun p h => (data.frameRead p (inContext p h)).2,
    contextWrite := fun p h => data.frameWrite p (inContext p h),
    frameRead := fun p h => (data.frameRead p (inFrame p h)).2,
    frameWrite := fun p h => data.frameWrite p (inFrame p h),
    descriptorRead := fun p h => (data.descRead p (geo.descriptor ▸ h)).2,
    linkRead := fun p h => (data.frameRead p (inLink p h)).2,
    imageRead := fun p h => (code.readable p (inText p h)).2,
    updateExec := code.updateExec, blocksExec := code.blockExec, returnCanonical := call.returnWord ▸ returnPC,
    updateCode := code.updateBytes, blockCode := code.blockBytes, table := code.table }
  · rw [call.pc]
    rcases siteView.isUpdate with rfl | rfl <;> rfl
  · have stack := data.stackSpace
    rw [regS, show s.regs.get .rsp - 336#64 + 8#64 = s.regs.get .rsp - 328#64 by bv_omega,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 328 ≤ _; omega)]
    change ((s.regs.get .rsp).toNat - 328) % 16 = 0
    have align := data.stackAlign
    omega
  · have stack := data.stackSpace
    rw [regS, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 336 ≤ _; omega)]
    change 768 ≤ (s.regs.get .rsp).toNat - 336
    omega
  · have stack := data.stackSpace
    have align := data.stackAlign
    rw [regC, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 328 ≤ _; omega)]
    change ((s.regs.get .rsp).toNat - 328) % 8 = 0
    omega
  · rw [geo.frame]
    exact regionSlice_valid _ _ _ data.frameValid (by decide : 0 + 768 ≤ 1104)
  · rw [geo.context]
    exact regionSlice_valid _ _ _ data.frameValid (by decide : 776 + 200 ≤ 1104)
  · rw [geo.link]
    exact regionSlice_valid _ _ _ data.frameValid (by decide : 768 + 8 ≤ 1104)
  · rw [geo.code]
    exact regionSlice_valid _ _ _ code.imageValid (by decide : 176 + 2384 ≤ 2624)
  · rw [geo.context, geo.frame]
    intro p hit
    exact regionSlices_disjoint _ 0 768 776 200 data.frameValid (by decide) (by decide : 776 + 200 ≤ 1104) p
      ⟨hit.2, hit.1⟩
  · rw [geo.context, geo.descriptor]
    exact data.descSeparate.2
  · rw [geo.context, geo.link]
    intro p hit
    exact regionSlices_disjoint _ 768 8 776 200 data.frameValid (by decide) (by decide : 776 + 200 ≤ 1104) p
      ⟨hit.2, hit.1⟩
  · rw [geo.frame, geo.descriptor]
    exact data.descSeparate.1
  · rw [geo.frame, geo.link]
    exact regionSlices_disjoint _ 0 768 768 8 data.frameValid (by decide) (by decide : 768 + 8 ≤ 1104)
  · intro p hit
    rcases hit with (desc | link | text) | ctx | frame
    · exact (data.descRead p (geo.descriptor ▸ desc)).1
    · exact (data.frameRead p (inLink p link)).1
    · exact (code.readable p (inText p text)).1
    · exact (data.frameRead p (inContext p ctx)).1
    · exact (data.frameRead p (inFrame p frame)).1

end Crypto.Ed25519.Hash.X86_64
