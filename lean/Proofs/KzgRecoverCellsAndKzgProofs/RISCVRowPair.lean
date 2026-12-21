import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRowLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows

open Blocks (Context Path)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations PublicFlow flow_fragment)

private theorem args_trace (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (code .args) s = observations (code .args) t := by
  have ready : PublicFlow [2] s t := by
    refine ⟨pc,?_⟩
    intro x h
    simp only [List.mem_singleton] at h
    subst x
    exact sp
  exact (flow_fragment (ops := code .args) (after := []) (by decide +kernel) ready).1

variable {c : Context} {s t : CPU}

theorem Body.paired (h : Body c s) (g : Body c t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ log, Path c s log (launched c s) ∧ Path c t log (launched c t) ∧
      log.length = (code .args).length + 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : launchLog c s = launchLog c t := by
    rw [launchLog,launchLog,args_trace _ _ pc sp,h.pcAtCall,g.pcAtCall]
  refine ⟨_,h.run,eq.symm ▸ g.run,?_⟩
  rfl

#print axioms Body.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
