import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointerTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Kzg.BatchImages.IndexCheck.RISCV64 (site dispatch target)
open Crypto.Kzg.BatchResult (required)
open Crypto.RISCV64 (CPU Access)

variable {c : Context} {l : Layout} {v : Input} {s t : CPU}

attribute [local irreducible] beforeCall

theorem Launch.paired (d : Launch c l v s) (e : Launch c l v t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ events, Path c s events (invoked s v) ∧ Path c t events (invoked t v) ∧
      events.length ≤ 40 := by
  have pc := d.loaded.pc.trans e.loaded.pc.symm
  obtain ⟨front,len⟩ := d.toReach.same e.toReach sp
  have logs : prefixLog s = prefixLog t := congrArg₂ List.append front (d.log e sp)
  have same : launchLog s = launchLog t := by
    rw [launchLog,launchLog,logs,callLog,callLog,d.prepared.pc,e.prepared.pc,pc]
  refine ⟨_,d.run,same.symm ▸ e.run,?_⟩
  rw [launchLog,prefixLog,List.length_append,List.length_append]
  have n : (pointerLog s).length = 6 := rfl
  have m : (callLog s).length = 1 := rfl
  omega

#print axioms Launch.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
