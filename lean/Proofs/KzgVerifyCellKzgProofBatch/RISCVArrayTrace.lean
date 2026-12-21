import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayStages

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays

open Blocks (Context Path)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (flow_fragment PublicFlow)


variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU}

theorem Start.trace (h : Start c l v u s) (g : Start c l v w t)
    (sp : s.reg 2 = t.reg 2) : events s = events t := by
  have pc := h.passed.pc.trans g.passed.pc.symm
  have ready : PublicFlow [2] s t := by
    refine ⟨pc,?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact sp
  exact (flow_fragment (ops := ops) (after := []) (by decide +kernel) ready).1

theorem Start.paired (h : Start c l v u s) (g : Start c l v w t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ log, Path c s log (cpu s) ∧ Path c t log (cpu t) ∧ log.length = 34 :=
  ⟨_,h.path,(h.trace g sp).symm ▸ g.path,rfl⟩

#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays
