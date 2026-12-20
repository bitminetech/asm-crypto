import Proofs.KzgVerifyBlobKzgProof.X86PointSite
import Proofs.KzgVerifyBlobKzgProofBatch.PointRow
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointCall

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Address Region Authority)
open Crypto.KzgValidateG1.X86_64
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

def target (base : Address) := base - 7136#64
def link (r : PointRow) (base : Address) := base + if r.proof then 418#64 else 243#64

structure Frame (r : PointRow) (sp : Address) : Prop where
  room : 2568 ≤ sp.toNat
  away : (⟨sp - 2568#64,2568⟩ : Region).Disjoint r.scratch
  linkValid : (⟨sp,8⟩ : Region).Valid

structure Entry (r : PointRow) (base : Address) (s : Cpu) : Prop where
  pc : s.rip = target base
  link : s.mem.readSize .q (s.regs.get .rsp) = link r base
  inp : s.regs.get .rdi = r.source.base
  out : s.regs.get .rsi = r.output.base
  frame : Frame r (s.regs.get .rsp)
  live : s.ms = none

variable {r : PointRow} {base : Address} {s t : Cpu} {fast : Bool} {auth : Authority}

theorem Entry.source (h : Entry r base s) : callerInput s = r.source := by
  change (⟨s.regs.get .rdi,48⟩ : Region) = _
  rw [h.inp]
  rfl

theorem Entry.destination (h : Entry r base s) : output s = r.output := by
  change (⟨s.regs.get .rsi,144⟩ : Region) = _
  rw [h.out]
  rfl

theorem Entry.disjoint (h : Entry r base s) (v : r.Valid) : (workStack s).Disjoint (output s) := by
  rw [h.destination]
  exact fun p hit => h.frame.away p ⟨hit.1,v.buffer.inside p hit.2⟩

theorem Entry.resources (h : Entry r base s) (v : r.Valid)
    (g : PointSite fast (target base) s auth) :
    Resources fast (target base) s auth := by
  exact {
    pc := h.pc
    live := h.live
    room := h.frame.room
    stackAlign := g.stackAlign
    outputValid := by rw [h.destination];exact v.buffer.valid
    outputAligned := by rw [h.destination];exact v.buffer.aligned
    inputValid := by rw [h.source];exact v.source_info.1
    inputAligned := by rw [h.source];exact v.source_info.2.1
    linkValid := h.frame.linkValid
    returnPC := g.ret
    imageValid := g.imageValid
    pointValid := g.pointValid
    ownCode := g.ownCode
    pointCode := g.pointCode
    parser := g.parser
    subgroup := g.subgroup
    literals := g.literals
    separated := g.separated
    outputSeparate := h.disjoint v
    canonical := g.canonical
    read := g.read
    write := g.write
    execute := g.execute
    childParser := g.childParser
    childSubgroup := g.childSubgroup
    childReject := g.childReject
    childParserLink := g.childParserLink
  }

theorem Entry.same (h : Entry r base s) (k : Entry r base t)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (data : callerEncoded s = callerEncoded t) : Crypto.BlsKeyValidatePoint.X86_64.SamePublic s t :=
  ⟨stack,h.inp.trans k.inp.symm,h.out.trans k.out.symm,h.link.trans k.link.symm,data⟩

#print axioms Entry.resources
#print axioms Entry.same
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
