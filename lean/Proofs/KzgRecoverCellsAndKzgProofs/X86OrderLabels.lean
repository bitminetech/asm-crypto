import Proofs.KzgRecoverCellsAndKzgProofs.X86OrderMove

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {i : Nat}

theorem Frame.top (h : Frame c l v u s) (g : Frame c l v w t)
    (eq : u.regs.get .rsp = w.regs.get .rsp) : s.regs.get .rsp = t.regs.get .rsp := by
  have same : stack u = stack w := by simp only [stack,eq]
  rw [h.kept.stack,g.kept.stack,same]

theorem Cursor.logs (h : Cursor c l v u i s) (g : Cursor c l v w i t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockLog .test s = blockLog .test t ∧ blockLog .back s = blockLog .back t :=
  Control.same_trace s t h.kept.live g.kept.live pc sp

theorem Cursor.observe (h : Cursor c l v u i s) (g : Cursor c l v w i t)
    (pc : s.rip = t.rip) :
    blockLog .compare s = blockLog .compare t := by
  rw [blockLog,blockLog,watch _ h.kept.live,watch _ g.kept.live,pc,h.position,g.position]

theorem edges (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    blockLog .init s = blockLog .init t ∧ blockLog .reject s = blockLog .reject t := by
  simp only [blockLog,code,rangeEvents]
  rw [step_mov_reg_imm .d .rax _ (show Live s from ls),step_mov_reg_imm .d .rax _ (show Live t from lt)]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,pc]

theorem lengths (b : Block) (s : Cpu) :
    (blockLog b s).length ≤ (match b with | .compare => 5 | _ => 2) := by
  cases b <;> exact of_decide_eq_true rfl

#print axioms Frame.top
#print axioms Cursor.logs
#print axioms Cursor.observe
#print axioms edges
#print axioms lengths
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
