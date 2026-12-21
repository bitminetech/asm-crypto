import Proofs.KzgRecoverCellsAndKzgProofs.X86OrderStage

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

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {i : Nat}

theorem Cursor.branch (p : Permit c l v u) (h : Cursor c l v u i s) (pos : At c .test s) :
    Cursor c l v u i (move .test s) ∧
    (move .test s).rip = c.base + if i+1 < v.indices.length then 151#64 else 173#64 := by
  change s.rip = c.base + 145#64 at pos
  have b := Control.branch s h.kept.live (by rw [pos,BitVec.add_assoc]; exact p.done)
  rw [move,b]
  refine ⟨⟨h.keep ?_,h.index⟩,?_⟩
  · repeat' constructor
  · change s.rip + (if (s.regs.get .rcx).toNat < (Control.count s).toNat then 6#64 else 28#64) = _
    rw [h.index,h.count,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.look (p : Permit c l v u) (h : Cursor c l v u i s)
    (pos : At c .compare s) (more : i+1 < v.indices.length) :
    Cursor c l v u i (move .compare s) ∧
    (move .compare s).rip = c.base + if descends v i then 1421#64 else 167#64 := by
  change s.rip = c.base + 151#64 at pos
  obtain ⟨keep,idx,pc⟩ := effect s h.kept.live (by rw [pos,BitVec.add_assoc]; exact p.error)
  refine ⟨⟨h.keep keep,(congrArg BitVec.toNat idx).trans h.index⟩,?_⟩
  change (compared s).rip = _
  rw [pc,pos]
  simp only [h.decision more]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem Cursor.next (p : Permit c l v u) (h : Cursor c l v u i s)
    (pos : At c .back s) (more : i+1 < v.indices.length) :
    Cursor c l v u (i+1) (move .back s) ∧ At c .test (move .back s) := by
  change s.rip = c.base + 167#64 at pos
  have n : (s.regs.get .rcx + 1#64).toNat = i+1+1 := by
    have hi := h.ready.2.2.2.1
    rw [BitVec.toNat_add,h.index,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [move,Control.advance s h.kept.live (by rw [pos,BitVec.add_assoc]; exact p.loop),Control.increased _ h.kept.live]
  refine ⟨⟨h.keep ?_,?_⟩,?_⟩
  · simp (config := {decide := true}) [Keep,bank,Regs.get_set_ne]
  · simpa using n
  · change s.rip + (-22#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

#print axioms Cursor.branch
#print axioms Cursor.look
#print axioms Cursor.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
