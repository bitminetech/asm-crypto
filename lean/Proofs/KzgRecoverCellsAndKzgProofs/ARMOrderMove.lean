import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderStage

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {i : Nat}

theorem Cursor.branch (h : Cursor c l v u i s) (pos : At c .test s) :
    Cursor c l v u i (move .test s) ∧
    (move .test s).pc = c.base + if i+1 < v.indices.length then 152#64 else 180#64 := by
  change s.pc = c.base + 144#64 at pos
  have b := Control.branch s
  rw [move,b]
  refine ⟨⟨h.keep ?_,h.index⟩,?_⟩
  · repeat' constructor
  · change s.pc + (if (s.readReg64 .x26).toNat < (s.readReg64 .x25).toNat then 8#64 else 36#64) = _
    rw [h.index,h.count,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.look (p : Permit c l v u) (h : Cursor c l v u i s)
    (pos : At c .compare s) (more : i+1 < v.indices.length) :
    Cursor c l v u i (move .compare s) ∧
    (move .compare s).pc = c.base + if descends v i then 1232#64 else 172#64 := by
  change s.pc = c.base + 152#64 at pos
  obtain ⟨keep,idx,pc⟩ := effect s (h.reads p.entry more).1 (h.reads p.entry more).2
  refine ⟨⟨h.keep keep,(congrArg BitVec.toNat idx).trans h.index⟩,?_⟩
  change (compared s).pc = _
  rw [pc,pos]
  simp only [h.decision more]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.next (h : Cursor c l v u i s)
    (pos : At c .back s) (more : i+1 < v.indices.length) :
    Cursor c l v u (i+1) (move .back s) ∧ At c .test (move .back s) := by
  change s.pc = c.base + 172#64 at pos
  have n : (s.readReg64 .x26 + 1#64).toNat = i+1+1 := by
    have hi := h.ready.2.2.2.1
    rw [BitVec.toNat_add,h.index,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [move,Control.advance s]
  refine ⟨⟨h.keep ?_,?_⟩,?_⟩
  · repeat' constructor
  · exact n
  · change s.pc + (-28#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

#print axioms Cursor.branch
#print axioms Cursor.look
#print axioms Cursor.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
