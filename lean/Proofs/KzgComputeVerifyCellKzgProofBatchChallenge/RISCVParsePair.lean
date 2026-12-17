import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVParseRun

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.ParseEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.RISCV64

variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {s u : Crypto.RISCV64.CPU}
    (h : ParseEntry b q i stack fixed base s)
    (g : ParseEntry b q i stack fixed base u)
    (space : Allocation b q stack fixed)

theorem public_inputs (sp : s.reg 2#5 = u.reg 2#5)
    (count : s.reg 11#5 = u.reg 11#5) (link : s.reg 1#5 = u.reg 1#5) :
    SamePublic (h.parser space).borrowed (g.parser space).borrowed := by
  refine ⟨sp,h.output.trans g.output.symm,h.input.trans g.input.symm,count,rfl,link,?_⟩
  rw [borrowed_inputs,borrowed_inputs]
  exact (cell_fields (h.parser space) i rfl h.raw h.input).trans
    (cell_fields (g.parser space) i rfl g.raw g.input).symm

theorem paired (left right : Crypto.RISCV64.MemorySchedule (ownership b stack fixed).protected)
    (t k : Nat) (l : Context b stack fixed s) (r : Context b stack fixed u)
    (sp : s.reg 2#5 = u.reg 2#5) (count : s.reg 11#5 = u.reg 11#5)
    (link : s.reg 1#5 = u.reg 1#5) :
    ∃ es a d m n, Run h space left t l es a m ∧
      Run g space right k r es d n := by
  obtain ⟨_,_,es,one,two⟩ := serial_pair (h.public_inputs g space sp count link)
  obtain ⟨a,m,first⟩ := h.adapt space left t l one
  obtain ⟨d,n,second⟩ := g.adapt space right k r two
  exact ⟨es,a,d,m,n,first,second⟩

#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.ParseEntry
