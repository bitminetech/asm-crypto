import Proofs.KzgVerifyBlobKzgProof.ARMPointSite
import Proofs.KzgVerifyBlobKzgProofBatch.PointRow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
open Crypto.Baseline (Address Region Authority)
open Crypto.KzgValidateG1.ARM64
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Arm64 (State)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes)

def target (base : Crypto.Baseline.Address) := base - 5216#64
def link (r : PointRow) (base : Crypto.Baseline.Address) := base + if r.proof then 368#64 else 248#64

structure Frame (r : PointRow) (sp : Crypto.Baseline.Address) : Prop where
  room : 2736 ≤ sp.toNat
  away : (⟨sp - 2736#64,2736⟩ : Region).Disjoint r.scratch
  inputAway : (⟨sp - 2640#64,2640⟩ : Region).Disjoint r.input

structure Entry (r : PointRow) (base : Crypto.Baseline.Address) (s : State) : Prop where
  pc : s.pc = target base
  link : s.readReg64 .lr = link r base
  inp : s.readReg64 .x0 = r.source.base
  out : s.readReg64 .x1 = r.output.base
  frame : Frame r (s.sp)
  live : s.status = .Running

variable {r : PointRow} {base : Crypto.Baseline.Address} {s t : State}

theorem Entry.source (h : Entry r base s) : input s = r.source := by
  change (⟨s.readReg64 .x0,48⟩ : Region) = _
  rw [h.inp]
  rfl

theorem Entry.destination (h : Entry r base s) : output s = r.output := by
  change (⟨s.readReg64 .x1,144⟩ : Region) = _
  rw [h.out]
  rfl

theorem Entry.disjoint (h : Entry r base s) (v : r.Valid) : (stack s).Disjoint (output s) := by
  rw [h.destination]
  exact fun p hit => h.frame.away p ⟨hit.1,v.buffer.inside p hit.2⟩

theorem Entry.resources (h : Entry r base s) (v : r.Valid)
    (g : PointSite (target base) s) :
    Resources (target base) s := by
  have away : (BlsKeyValidatePoint.ARM64.stack s).Disjoint (input s) := by
    rw [h.source]
    exact fun p hit => h.frame.inputAway p ⟨hit.1,v.source_info.2.2 p hit.2⟩
  exact {
    pc := h.pc
    live := h.live
    outerImage := g.outerImage
    pointImage := g.pointImage
    entryAligned := g.entryAligned
    linkAligned := g.linkAligned
    stackSpace := h.frame.room
    stackSeparate := g.stackSeparate
    stackRead := g.stackRead
    stackWrite := g.stackWrite
    outputValid := by rw [h.destination];exact v.buffer.valid
    outputAligned := by rw [h.destination];exact v.buffer.aligned
    outputSeparate := fun x hit hbad => hbad.elim (g.outputShared x hit) (fun st => h.disjoint v x ⟨st,hit⟩)
    outputWrite := g.outputWrite
    parser := {
      stackAvailable := Nat.le_trans (by decide : 2640 ≤ 2736) (h.frame.room)
      alignedStack := g.parser.alignedStack
      alignedEntry := g.parser.alignedEntry
      alignedLink := g.parser.alignedLink
      alignedInput := by unfold BlsKeyValidatePoint.ARM64.parserInput; rw [h.source];exact v.source_info.2.1
      inputValid := by unfold BlsKeyValidatePoint.ARM64.parserInput; rw [h.source];exact v.source_info.1
      codeValid := g.parser.codeValid
      literalValid := g.parser.literalValid
      literalAligned := g.parser.literalAligned
      loaded := g.parser.loaded
      stackInput := away
      stackCode := g.parser.stackCode
      stackLiteral := g.parser.stackLiteral
      inputRead := g.parser.inputRead
      stackRead := g.parser.stackRead
      stackWrite := g.parser.stackWrite
      literalRead := g.parser.literalRead
      literals := g.parser.literals
    }
    subgroup := g.subgroup
  }

theorem Entry.same (h : Entry r base s) (k : Entry r base t)
    (stack : s.sp = t.sp)
    (data : inputBytes s = inputBytes t) : Crypto.BlsKeyValidatePoint.ARM64.SamePublic s t :=
  ⟨stack,h.inp.trans k.inp.symm,h.out.trans k.out.symm,h.link.trans k.link.symm,data⟩

#print axioms Entry.resources
#print axioms Entry.same
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
