import Proofs.KzgRecoverCellsAndKzgProofs.RISCVIndexPaired

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.RISCV64
open Crypto.Kzg.BatchImages.IndexCheck.RISCV64 (test gate resume)
open Crypto.Kzg.BatchImages.IndexCheck (Request)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)

variable {c : Context} {l : Layout} {v : Input} {s t : CPU}

def Preserved (s t : CPU) : Prop :=
  t.mem = stackMemory s

structure Passed (c : Context) (l : Layout) (v : Input) (s t : CPU) : Prop where
  ready : (Request.recover v).Continue
  pc : t.pc = c.base + 114#64
  kept : Retained l v s t
  saved : Preserved s t
  image : Installed c t

structure Invalid (c : Context) (l : Layout) (v : Input) (s t : CPU) : Prop where
  ref : reference v = (16,none)
  pc : t.pc = c.base + 1104#64
  status : t.reg 10 = 16
  kept : Retained l v s t
  saved : Preserved s t
  image : Installed c t

variable {es fs : List (List Crypto.RISCV64.Access)}

private theorem tested_eq (s : CPU) (v : Input) :
    tested s v = execute (test (.recover v)) (inspected s v) := rfl

attribute [local irreducible] beforeCall inspected tested

theorem Checked.preserved (h : Checked c l v s es fs) (d : Launch c l v s) :
    Preserved s (tested s v) := by
  unfold Preserved
  rw [tested_eq]
  rw [gate]
  change (inspected s v).mem = _
  rw [h.memory]
  simp only [invoked,child,BatchImages.CellRoutine.RISCV64.Calls.entered,CPU.put,d.prepared.mem]

theorem Checked.next (h : Checked c l v s es fs) (d : Launch c l v s) :
    ((Request.recover v).Continue → Passed c l v s (tested s v)) ∧
    (¬ (Request.recover v).Continue → Invalid c l v s (tested s v)) := by
  have saved := h.preserved d
  constructor
  · intro ok
    have eq := h.status.same (q := .recover v) (r := .recover v) (.inl ⟨rfl,ok⟩) ⟨rfl,rfl⟩
    have pos : (tested s v).pc = s.pc + 114#64 := by
      rw [tested_eq]
      rw [gate,eq,if_pos rfl]
      change (inspected s v).pc + 4#64 = _
      rw [h.position]
      change s.pc + 110#64 + 4#64 = _
      rw [BitVec.add_assoc]
      rfl
    rw [d.loaded.pc] at pos
    exact ⟨ok,pos,h.kept,saved,h.installed⟩
  · intro bad
    obtain ⟨pos,ref,rc⟩ := h.route.resolve_left (fun go => bad go.2)
    rw [d.loaded.pc] at pos
    exact ⟨ref,pos,rc,h.kept,saved,h.installed⟩

#print axioms Checked.preserved
#print axioms Checked.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
