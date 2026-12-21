import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderStage

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {i : Nat}

theorem Cursor.branch (h : Cursor c l v u i s) (pos : At c .test s) :
    Cursor c l v u i (move .test s) ∧
    (move .test s).pc = c.base + if i+1 < v.indices.length then 120#64 else 142#64 := by
  change s.pc = c.base + 116#64 at pos
  have b := Control.branch s
  rw [move,b]
  refine ⟨⟨h.keep ?_,h.index⟩,?_⟩
  · unfold Keep bank; simp [CPU.reg]
  · change s.pc + (if (s.reg 5).toNat < (s.reg 23).toNat then 4#64 else 26#64) = _
    rw [h.index,h.count,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.look (h : Cursor c l v u i s)
    (pos : At c .compare s) (more : i+1 < v.indices.length) :
    Cursor c l v u i (move .compare s) ∧
    (move .compare s).pc = c.base + if descends v i then 1234#64 else 138#64 := by
  change s.pc = c.base + 120#64 at pos
  obtain ⟨keep,idx,pc⟩ := effect s
  refine ⟨⟨h.keep keep,(congrArg BitVec.toNat idx).trans h.index⟩,?_⟩
  change (compared s).pc = _
  rw [pc,pos]
  simp only [h.decision more]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.next (h : Cursor c l v u i s)
    (pos : At c .back s) (more : i+1 < v.indices.length) :
    Cursor c l v u (i+1) (move .back s) ∧ At c .test (move .back s) := by
  change s.pc = c.base + 138#64 at pos
  have n : (s.reg 5 + 1#64).toNat = i+1+1 := by
    have hi := h.ready.2.2.2.1
    rw [BitVec.toNat_add,h.index,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [move,Control.advance s]
  refine ⟨⟨h.keep ?_,?_⟩,?_⟩
  · simp (config := {decide := true}) [Keep,bank,CPU.put,CPU.reg]
  · simp (config := {decide := true}) [CPU.put,CPU.reg] at n ⊢; exact n
  · change s.pc + (-22#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

#print axioms Cursor.branch
#print axioms Cursor.look
#print axioms Cursor.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
