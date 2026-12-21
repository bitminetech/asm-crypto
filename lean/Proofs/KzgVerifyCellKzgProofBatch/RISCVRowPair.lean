import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Blocks (Context Path)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations PublicFlow flow_fragment)

private theorem args_trace (r : Rows) (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (args r) s = observations (args r) t := by
  have ready : PublicFlow [2] s t := by
    refine ⟨pc,?_⟩
    intro x h
    simp only [List.mem_singleton] at h
    subst x
    exact sp
  exact (flow_fragment (ops := args r) (after := []) (by cases r <;> decide +kernel) ready).1

variable {c : Context} {r : Rows} {s t : CPU}

theorem Body.paired (h : Body c r s) (g : Body c r t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ log, Path c s log (launched c r s) ∧ Path c t log (launched c r t) ∧
      log.length = (args r).length + 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : launchLog c r s = launchLog c r t := by
    rw [launchLog,launchLog,args_trace _ _ _ pc sp,h.pcAtCall,g.pcAtCall]
  refine ⟨_,h.run,eq.symm ▸ g.run,?_⟩
  cases r <;> rfl

#print axioms Body.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
