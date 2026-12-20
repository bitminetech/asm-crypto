import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeStart

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 46000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.RISCV64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript (source scalar source_usable scalar_usable)
open Crypto.RISCV64 (CPU Access MemorySchedule)

open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure Resources (parent : BorrowScope) (base : Address) (r : Region) (cpu : CPU) : Prop where
  apart : (stackRegion cpu).Disjoint r
  held : ∀ p, r.Contains p → parent.protected p
  protect : ∀ p, (scope base cpu).protected p → parent.protected p
  use : ∀ p, (scope base cpu).exclusive p → parent.exclusive p
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  fetchSuffix : ∀ (r : Image) (j : Fin 2),
    cpu.mem.read8 (r.address base + BitVec.ofNat 64 (byteLength r.bytes + j.val)) = r.suffix[j.val]!.toBitVec
  imageValid : ∀ r, (imageRegion base r).Valid
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackRoom : 368 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  constantsValid : (constantsRegion base).Valid
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constants : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  read : ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  write : ∀ p, r.Contains p → cpu.mem.canWrite p 1 = true

variable {parent : BorrowScope} {y : Bool} {l : BlobRow} {p : Placement} {base : Address}
    {s : CPU}

theorem Start.regions (h : Start y l p base s) :
    inputRegion (launch y p base s) = source l.scratch l.count l.index y ∧
    outputRegion (launch y p base s) = scalar l.scratch l.count l.index y := by
  obtain ⟨_,_,_,inp,out,_⟩ := h.enter
  unfold inputRegion outputRegion
  change (launch y p base s).reg 10#5 = _ at inp
  change (launch y p base s).reg 11#5 = _ at out
  rw [inp,out]
  cases y <;> exact ⟨rfl,rfl⟩

def Start.invoke (h : Start y l p base s) (v : l.Valid)
    (g : Resources parent (Serializer.target base) l.scratch (launch y p base s)) :
    Invocation (Serializer.target base) := by
  have src := h.regions.1
  have dst := h.regions.2
  have pc := h.enter.2.1

  have srcOk := source_usable v.ready v.range y
  have dstOk := scalar_usable v.ready v.range y
  exact {
    cpu := launch y p base s
    pc := pc
    images := g.images
    fetchSuffix := g.fetchSuffix
    imageValid := g.imageValid
    executable := g.executable
    imageAlign := g.imageAlign
    stackAlign := g.stackAlign
    returnAlign := g.returnAlign
    inputAlign := by rw [src];exact srcOk.2.1
    constantsAlign := g.constantsAlign
    stackRoom := g.stackRoom
    stackValid := g.stackValid
    inputValid := by rw [src];exact srcOk.1
    outputValid := by rw [dst];exact dstOk.1.valid
    constantsValid := g.constantsValid
    outputInput := by rw [dst,src];exact dstOk.2
    stackInput := by rw [src];exact fun q hit => g.apart q ⟨hit.1,srcOk.2.2 q hit.2⟩
    stackOutput := by rw [dst];exact fun q hit => g.apart q ⟨hit.1,dstOk.1.inside q hit.2⟩
    scopeSeparated := g.scopeSeparated
    readInput := by rw [src];exact fun q hit => g.read q (srcOk.2.2 q hit)
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := by rw [dst];exact fun q hit => g.write q (dstOk.1.inside q hit)
    constants := g.constants
    inverse := g.inverse }

theorem Start.site (h : Start y l p base s) (v : l.Valid)
    (g : Resources parent (Serializer.target base) l.scratch (launch y p base s)) :
    Serializer.Site parent base l.scratch l.count l.index y (h.invoke v g) := by
  refine ⟨h.regions.1,h.regions.2,h.enter.2.2.1,?_,g.held,g.protect,g.use⟩
  exact g.apart

#print axioms Start.regions
#print axioms Start.invoke
#print axioms Start.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
