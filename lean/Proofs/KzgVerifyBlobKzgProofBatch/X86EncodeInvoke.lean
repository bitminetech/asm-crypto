import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeStart

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 46000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript (source scalar source_usable scalar_usable)
open X86 (Cpu Mem)

open X86 (Val canonical)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrCanonical.X86_64 (stack)

structure Resources (parent : BorrowScope) (base : Address) (r : Region) (cpu : Cpu) (authority : Authority) : Prop where
  apart : (wideStack cpu).Disjoint r
  held : ∀ p, r.Contains p → parent.protected p
  protect : ∀ p, (scope base cpu).protected p → parent.protected p
  use : ∀ p, (scope base cpu).exclusive p → parent.exclusive p
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  constantAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  imageValid : ∀ r, (imageRegion base r).Valid
  constantsValid : (constantsRegion base).Valid
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ j, r.Disjoint (imageRegion base j)
  outputConstants : r.Disjoint (constantsRegion base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu
    (Crypto.Kzg.FrCanonical.X86_64.multiplyBase (canonicalBase base))) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (Crypto.Kzg.FrCanonical.X86_64.multiplyBase (canonicalBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  read : ∀ p, r.Contains p → canonical p = true ∧ authority.readable p
  write : ∀ p, r.Contains p → canonical p = true ∧ authority.writable p

variable {parent : BorrowScope} {y : Bool} {l : BlobRow} {p : Placement} {base : Address}
    {adx : Bool} {rights : Authority} {s : Cpu}

theorem Start.regions (h : Start y l p base adx rights s) :
    inputRegion (launch y p base s) = source l.scratch l.count l.index y ∧
    outputRegion (launch y p base s) = scalar l.scratch l.count l.index y := by
  obtain ⟨_,_,_,inp,out,_⟩ := h.enter
  unfold inputRegion outputRegion
  rw [inp,out]
  cases y <;> exact ⟨rfl,rfl⟩

def Start.invoke (h : Start y l p base adx rights s) (v : l.Valid)
    (g : Resources parent (Serializer.target base) l.scratch (launch y p base s) rights) :
    Invocation (Serializer.target base) := by
  have src := h.regions.1
  have dst := h.regions.2
  have pc := h.enter.2.1
  have live := h.enter.2.2.2.2.2.2.2
  have srcOk := source_usable v.ready v.range y
  have dstOk := scalar_usable v.ready v.range y
  exact {
    cpu := launch y p base s
    authority := rights
    pc := pc
    live := live
    images := g.images
    stackAlign := g.stackAlign
    inputAlign := by rw [src];exact srcOk.2.1
    constantAlign := g.constantAlign
    stackValid := g.stackValid
    imageValid := g.imageValid
    inputValid := by rw [src];exact srcOk.1
    outputValid := by rw [dst];exact dstOk.1.valid
    constantsValid := g.constantsValid
    outputInput := by rw [dst,src];exact dstOk.2
    stackInput := by rw [src];exact fun q hit => g.apart q ⟨hit.1,srcOk.2.2 q hit.2⟩
    stackOutput := by rw [dst];exact fun q hit => g.apart q ⟨hit.1,dstOk.1.inside q hit.2⟩
    stackConstants := g.stackConstants
    stackImages := g.stackImages
    outputImages := by rw [dst];exact fun j q hit => g.outputImages j q ⟨dstOk.1.inside q hit.1,hit.2⟩
    outputConstants := by rw [dst];exact fun q hit => g.outputConstants q ⟨dstOk.1.inside q hit.1,hit.2⟩
    imageRights := g.imageRights
    readInput := by rw [src];exact fun q hit => g.read q (srcOk.2.2 q hit)
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := by rw [dst];exact fun q hit => g.write q (dstOk.1.inside q hit)
    returnCanonical := g.returnCanonical
    modulusImage := g.modulusImage
    inverseImage := g.inverseImage }

theorem Start.site (h : Start y l p base adx rights s) (v : l.Valid)
    (g : Resources parent (Serializer.target base) l.scratch (launch y p base s) rights) :
    Serializer.Site parent base l.scratch l.count l.index y (h.invoke v g) := by
  refine ⟨h.regions.1,h.regions.2,h.enter.2.2.1,?_,g.held,g.protect,g.use⟩
  intro q hit
  exact g.apart q ⟨by
    have small : (ownedStack (launch y p base s)).Contains q := hit.1
    unfold ownedStack Region.Contains at small
    change (wideStack (launch y p base s)).Contains q
    unfold wideStack Region.Contains at *
    simp only at small ⊢
    omega,hit.2⟩

#print axioms Start.regions
#print axioms Start.invoke
#print axioms Start.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
