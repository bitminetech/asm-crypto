import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMParseRun

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.ParseEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.ARM64

variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {s u : Arm64.State}
    (h : ParseEntry b q i stack fixed base s)
    (g : ParseEntry b q i stack fixed base u)
    (space : Allocation b q stack fixed)

theorem public_inputs (sp : s.sp = u.sp)
    (count : s.readReg64 .x1 = u.readReg64 .x1) (link : s.readReg64 .lr = u.readReg64 .lr) :
    SamePublic (h.parser space).borrowed (g.parser space).borrowed := by
  refine ⟨sp,h.output.trans g.output.symm,h.input.trans g.input.symm,count,rfl,link,?_⟩
  rw [borrowed_inputs,borrowed_inputs]
  exact (cell_fields (h.parser space) i rfl h.raw h.input).trans
    (cell_fields (g.parser space) i rfl g.raw g.input).symm

theorem paired (left right : Crypto.ARM64.Imported.BorrowEnvironment (ownership b stack fixed) (fun _ => True))
    (t k : Nat)
    (sp : s.sp = u.sp) (count : s.readReg64 .x1 = u.readReg64 .x1)
    (link : s.readReg64 .lr = u.readReg64 .lr) :
    ∃ es a d, Run h space left t es a ∧
      Run g space right k es d := by
  obtain ⟨_,_,es,one,two⟩ := serial_pair (h.public_inputs g space sp count link)
  obtain ⟨a,first⟩ := h.adapt space left t one
  obtain ⟨d,second⟩ := g.adapt space right k two
  exact ⟨es,a,d,first,second⟩

#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.ParseEntry
