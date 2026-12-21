import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderMove

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins li lift)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {i : Nat}

theorem Frame.top (h : Frame c l v u s) (g : Frame c l v w t)
    (eq : u.reg 2 = w.reg 2) : s.reg 2 = t.reg 2 := by
  have same : stack u = stack w := by simp only [stack,eq]
  rw [h.kept.stack,g.kept.stack,same]

theorem Cursor.logs (pc : s.pc = t.pc) :
    blockLog .test s = blockLog .test t ∧ blockLog .back s = blockLog .back t :=
  Control.same_trace s t pc

theorem Cursor.observe (h : Cursor c l v u i s) (g : Cursor c l v w i t)
    (pc : s.pc = t.pc) :
    blockLog .compare s = blockLog .compare t := by
  rw [blockLog,blockLog,watch,watch,pc,h.position,g.position]

theorem edges (pc : s.pc = t.pc) :
    blockLog .init s = blockLog .init t ∧ blockLog .reject s = blockLog .reject t := by
  simp (config := {decide := true}) [blockLog,code,observations,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,pc]

theorem lengths (b : Block) (s : CPU) :
    (blockLog b s).length ≤ (match b with | .compare => 5 | _ => 2) := by
  cases b <;> exact of_decide_eq_true rfl

#print axioms Frame.top
#print axioms Cursor.logs
#print axioms Cursor.observe
#print axioms edges
#print axioms lengths
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
