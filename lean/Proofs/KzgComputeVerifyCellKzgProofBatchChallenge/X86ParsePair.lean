import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ParseRun

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.ParseEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.X86_64

variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {auth other : Authority} {s u : X86.Cpu}
    (h : ParseEntry b q i stack fixed base auth s)
    (g : ParseEntry b q i stack fixed base other u)
    (space : Allocation b q stack fixed)

theorem public_inputs (sp : s.regs.get .rsp = u.regs.get .rsp)
    (count : s.regs.get .rsi = u.regs.get .rsi) (link : s.mem.readSize .q (s.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp)) :
    SamePublic (h.parser space).borrowed (g.parser space).borrowed := by
  refine ⟨sp,h.output.trans g.output.symm,h.input.trans g.input.symm,count,rfl,link,?_⟩
  exact (cell_fields (h.parser space).borrowed i rfl h.raw h.input).trans
    (cell_fields (g.parser space).borrowed i rfl g.raw g.input).symm

theorem paired (left right : Crypto.X86_64.Environment (ownership b stack fixed))
    (t k : Nat)
    (sp : s.regs.get .rsp = u.regs.get .rsp) (count : s.regs.get .rsi = u.regs.get .rsi)
    (link : s.mem.readSize .q (s.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp)) :
    ∃ es a d, Run h space left t es a ∧
      Run g space right k es d := by
  obtain ⟨_,_,es,one,two⟩ := serial_pair (h.public_inputs g space sp count link)
  obtain ⟨a,first⟩ := h.adapt space left t one
  obtain ⟨d,second⟩ := g.adapt space right k two
  exact ⟨es,a,d,first,second⟩

#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.ParseEntry
