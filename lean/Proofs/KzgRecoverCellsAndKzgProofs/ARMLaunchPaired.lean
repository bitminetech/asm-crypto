import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointerTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Kzg.BatchImages.IndexCheck.ARM64 (site dispatch target)
open Crypto.Kzg.BatchResult (required)
open Arm64

variable {c : Context} {l : Layout} {v : Input} {s t : State}

attribute [local irreducible] beforeCall

theorem Launch.paired (d : Launch c l v s) (e : Launch c l v t)
    (sp : s.sp = t.sp) :
    ∃ events, Path c s events (invoked s v) ∧ Path c t events (invoked t v) ∧
      events.length ≤ 34 := by
  have pc := d.loaded.pc.trans e.loaded.pc.symm
  obtain ⟨front,len⟩ := d.toReach.same e.toReach sp
  have logs : prefixLog s = prefixLog t := congrArg₂ List.append front (d.log e sp)
  have stk : stack s = stack t := by simp only [stack,sp]
  have same : launchLog s v = launchLog t v := by
    rw [launchLog,launchLog,logs,callLog,callLog,d.prepared.sp,e.prepared.sp,pc,stk]
  refine ⟨_,d.run,same.symm ▸ e.run,?_⟩
  rw [launchLog,prefixLog,List.length_append,List.length_append]
  have n : (pointerLog s).length = 6 := rfl
  have m : (callLog s v).length = 1 := rfl
  omega

#print axioms Launch.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
