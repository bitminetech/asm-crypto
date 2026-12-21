import Proofs.KzgRecoverCellsAndKzgProofs.ARMRowLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows

open Blocks (Context Path)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

private theorem args_events (s : State) :
    decodedEvents (code .args) s = observations s.pc s.sp (s.pc + 12#64) [[],[]] := by
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,observations,
    execInstWithSvc,execAddSubShift,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,BitVec.add_assoc]

variable {c : Context} {s t : State}

theorem Body.paired (h : Body c s) (g : Body c t)
    (sp : s.sp = t.sp) :
    ∃ log, Path c s log (launched c s) ∧ Path c t log (launched c t) ∧
      log.length = (code .args).length + 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : launchLog c s = launchLog c t := by
    rw [launchLog,launchLog,args_events s,args_events t,
      h.stack,g.stack,pc,sp]
  refine ⟨_,h.run,eq.symm ▸ g.run,?_⟩
  rfl

#print axioms Body.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
