import Proofs.KzgRecoverCellsAndKzgProofs.X86RowLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows

open Blocks (Context Path)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.Kzg.BatchImages.X86_64 (record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

private theorem args_events (s : Cpu) (live : s.ms = none) :
    rangeEvents (code .args) s = record s.rip (code .args) [[],[],[],[]] := by
  simp only [code,rangeEvents,record]
  rw [step_shift_reg_nonzero _ _ _ _ live (by decide),
    step_lea _ .rdx _ (by exact live) rfl,step_lea _ .rdi _ (by exact live) rfl]
  simp (config := {decide := true}) [localAccesses,operandAccess,dataAccesses,BitVec.add_assoc]

variable {c : Context} {s t : Cpu}

theorem Body.paired (h : Body c s) (g : Body c t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (launched c s) ∧ Path c t log (launched c t) ∧
      log.length = (code .args).length + 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : launchLog c s = launchLog c t := by
    rw [launchLog,launchLog,args_events _ h.live,args_events _ g.live,
      Calls.callPush,Calls.callPush,h.pcAtCall,g.pcAtCall,h.stack,g.stack,pc,sp]
  refine ⟨_,h.run,eq.symm ▸ g.run,?_⟩
  rfl

#print axioms Body.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
