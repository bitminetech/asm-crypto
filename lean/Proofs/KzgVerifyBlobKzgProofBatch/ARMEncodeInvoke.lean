import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeStart

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 46000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.ARM64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript (source scalar source_usable scalar_usable)
open Arm64 (State)
open Crypto.Kzg.FrMul (negInverse)

open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure Resources (parent : BorrowScope) (base : Address) (r : Region) (cpu : State) : Prop where
  apart : (stackRegion cpu).Disjoint r
  held : ∀ p, r.Contains p → parent.protected p
  protect : ∀ p, (scope base cpu).protected p → parent.protected p
  use : ∀ p, (scope base cpu).exclusive p → parent.exclusive p
  image : (codeImage base).CodeLoaded cpu.mem
  canonicalImage : (Crypto.Kzg.FrCanonical.ARM64.codeImage (canonicalBase base)).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (Crypto.Kzg.FrCanonical.ARM64.multiplyBase (canonicalBase base))).CodeLoaded cpu.mem
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackAligned : cpu.spAligned = true
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  canonicalValid : (canonicalRegion base).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackValid : (stackRegion cpu).Valid
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackCanonical : (stackRegion cpu).Disjoint (canonicalRegion base)
  stackMultiply : (stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (stackRegion cpu).Disjoint (constantsRegion base)
  outputCode : r.Disjoint (codeRegion base)
  outputCanonical : r.Disjoint (canonicalRegion base)
  outputMultiply : r.Disjoint (multiplyRegion base)
  outputConstants : r.Disjoint (constantsRegion base)
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse
  read : ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  write : ∀ p, r.Contains p → cpu.mem.canWrite p 1 = true

variable {parent : BorrowScope} {y : Bool} {l : BlobRow} {p : Placement} {base : Address}
    {s : State}

theorem Start.regions (h : Start y l p base s) :
    inputRegion (launch y p base s) = source l.scratch l.count l.index y ∧
    outputRegion (launch y p base s) = scalar l.scratch l.count l.index y := by
  obtain ⟨_,_,_,inp,out,_⟩ := h.enter
  unfold inputRegion outputRegion
  rw [inp,out]
  cases y <;> exact ⟨rfl,rfl⟩

def Start.invoke (h : Start y l p base s) (v : l.Valid)
    (g : Resources parent (Serializer.target base) l.scratch (launch y p base s)) :
    Invocation (Serializer.target base) := by
  have src := h.regions.1
  have dst := h.regions.2
  have pc := h.enter.2.1
  have live := h.enter.2.2.2.2.2.2.2
  have srcOk := source_usable v.ready v.range y
  have dstOk := scalar_usable v.ready v.range y
  exact {
    cpu := launch y p base s
    live := live
    pc := pc
    image := g.image
    canonicalImage := g.canonicalImage
    multiplyImage := g.multiplyImage
    returnAligned := g.returnAligned
    stackAligned := g.stackAligned
    inputAligned := by rw [src];exact srcOk.2.1
    constantAligned := g.constantAligned
    codeValid := g.codeValid
    canonicalValid := g.canonicalValid
    multiplyValid := g.multiplyValid
    constantsValid := g.constantsValid
    stackValid := g.stackValid
    inputValid := by rw [src];exact srcOk.1
    outputValid := by rw [dst];exact dstOk.1.valid
    stackCode := g.stackCode
    stackCanonical := g.stackCanonical
    stackMultiply := g.stackMultiply
    stackConstants := g.stackConstants
    outputInput := by rw [dst,src];exact dstOk.2
    stackInput := by rw [src];exact fun q hit => g.apart q ⟨hit.1,srcOk.2.2 q hit.2⟩
    stackOutput := by rw [dst];exact fun q hit => g.apart q ⟨hit.1,dstOk.1.inside q hit.2⟩
    outputCode := by rw [dst];exact fun q hit => g.outputCode q ⟨dstOk.1.inside q hit.1,hit.2⟩
    outputCanonical := by rw [dst];exact fun q hit => g.outputCanonical q ⟨dstOk.1.inside q hit.1,hit.2⟩
    outputMultiply := by rw [dst];exact fun q hit => g.outputMultiply q ⟨dstOk.1.inside q hit.1,hit.2⟩
    outputConstants := by rw [dst];exact fun q hit => g.outputConstants q ⟨dstOk.1.inside q hit.1,hit.2⟩
    readInput := by rw [src];exact fun q hit => g.read q (srcOk.2.2 q hit)
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := by rw [dst];exact fun q hit => g.write q (dstOk.1.inside q hit)
    constantsMatch := g.constantsMatch
    inverseMatch := g.inverseMatch }

theorem Start.site (h : Start y l p base s) (v : l.Valid)
    (g : Resources parent (Serializer.target base) l.scratch (launch y p base s)) :
    Serializer.Site parent base l.scratch l.count l.index y (h.invoke v g) := by
  refine ⟨h.regions.1,h.regions.2,h.enter.2.2.1,?_,g.held,g.protect,g.use⟩
  exact g.apart

#print axioms Start.regions
#print axioms Start.invoke
#print axioms Start.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
