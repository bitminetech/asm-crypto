import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderMove

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {i : Nat}
attribute [local irreducible] compared

theorem Frame.top (h : Frame c l v u s) (g : Frame c l v w t)
    (eq : u.sp = w.sp) : s.sp = t.sp := by
  have same : stack u = stack w := by simp only [stack,eq]
  rw [h.kept.stack,g.kept.stack,same]

theorem Cursor.logs (h : Cursor c l v u i s) (g : Cursor c l v w i t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    blockLog .test s = blockLog .test t ∧ blockLog .back s = blockLog .back t :=
  Control.same_trace s t pc sp (BitVec.toNat_inj.mp (h.index.trans g.index.symm)) (BitVec.toNat_inj.mp (h.count.trans g.count.symm))

theorem Cursor.observe (p : Permit c l v u) (q : Permit c l v w)
    (h : Cursor c l v u i s) (g : Cursor c l v w i t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (more : i+1 < v.indices.length) :
    blockLog .compare s = blockLog .compare t := by
  obtain ⟨a,b⟩ := h.reads p.entry more
  obtain ⟨d,e⟩ := g.reads q.entry more
  rw [blockLog,blockLog,watch _ a b,watch _ d e,(effect _ a b).2.2,(effect _ d e).2.2,
    pc,sp,h.position,g.position]
  simp only [h.decision more,g.decision more]

theorem edges (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    blockLog .init s = blockLog .init t ∧ blockLog .reject s = blockLog .reject t := by
  simp (config := {decide := true}) [blockLog,code,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.advancePC,State.writeReg,State.writeReg64,pc,sp]

theorem lengths (b : Block) (s : State) :
    (blockLog b s).length ≤ (match b with | .compare => 5 | _ => 2) := by
  cases b <;> exact of_decide_eq_true rfl

#print axioms Frame.top
#print axioms Cursor.logs
#print axioms Cursor.observe
#print axioms edges
#print axioms lengths
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
