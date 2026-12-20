import Proofs.KzgVerifyBlobKzgProof.RISCVPointSite
import Proofs.KzgVerifyBlobKzgProofBatch.PointRow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointCall

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Address Region Authority)
open Crypto.KzgValidateG1.RISCV64
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

def target (base : Address) := base - 4448#64
def link (r : PointRow) (base : Address) := base + if r.proof then 324#64 else 194#64

structure Frame (r : PointRow) (sp : Address) : Prop where
  room : 2880 ≤ sp.toNat
  away : (⟨sp - 2880#64,2880⟩ : Region).Disjoint r.scratch

structure Entry (r : PointRow) (base : Address) (s : CPU) : Prop where
  pc : s.pc = target base
  link : s.reg 1#5 = link r base
  inp : s.reg 10#5 = r.source.base
  out : s.reg 11#5 = r.output.base
  frame : Frame r (s.reg 2#5)

variable {r : PointRow} {base : Address} {s t : CPU}

theorem Entry.source (h : Entry r base s) : callerInput s = r.source := by
  change (⟨s.reg 10#5,48⟩ : Region) = _
  rw [h.inp]
  rfl

theorem Entry.destination (h : Entry r base s) : output s = r.output := by
  change (⟨s.reg 11#5,144⟩ : Region) = _
  rw [h.out]
  rfl

theorem Entry.disjoint (h : Entry r base s) (v : r.Valid) : (fullStack s).Disjoint (output s) := by
  rw [h.destination]
  exact fun p hit => h.frame.away p ⟨hit.1,v.buffer.inside p hit.2⟩

theorem Entry.resources (h : Entry r base s) (v : r.Valid)
    (g : PointSite (target base) s) :
    Resources (target base) s := by
  exact {
    room := h.frame.room
    stackAlign := g.stackAlign
    inputAlign := by rw [h.source];exact v.source_info.2.1
    outputAlign := by rw [h.destination];exact v.buffer.aligned
    inputValid := by rw [h.source];exact v.source_info.1
    outputValid := by rw [h.destination];exact v.buffer.valid
    stackOutput := h.disjoint v
    literalValid := g.literalValid
    literal := g.literal
    readLiteral := g.readLiteral
    readInput := g.readInput
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    wrapper := g.wrapper
    wrapperSuffix := g.wrapperSuffix
    placement := g.placement
    aligned := g.aligned
    point := g.point
    pointSuffix := g.pointSuffix
    pointPlace := g.pointPlace
    parser := g.parser
    subgroup := g.subgroup
    separated := g.separated
    ram := g.ram
    link := g.link
  }

theorem Entry.same (h : Entry r base s) (k : Entry r base t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (data : callerBytes s = callerBytes t) : Crypto.BlsG1Uncompress.RISCV64.SamePublic s t :=
  ⟨stack,h.inp.trans k.inp.symm,h.out.trans k.out.symm,h.link.trans k.link.symm,data⟩

#print axioms Entry.resources
#print axioms Entry.same
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
