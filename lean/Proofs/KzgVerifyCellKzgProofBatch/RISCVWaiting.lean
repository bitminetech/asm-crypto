import Proofs.KzgVerifyCellKzgProofBatch.RISCVExitTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 1100000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.RISCV64 (startCode start_effect listCount stackMemory)
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame frame)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)

def failure (small : Bool) : Part := if small then .short else .mismatch

structure Waiting (c : Context) (s : CPU) (small : Bool) (t : CPU) : Prop where
  pc : t.pc = c.base + BitVec.ofNat 64 (offset (failure small))
  stack : t.reg 2 = (Entrance.stack s).body
  mem : t.mem = stackMemory s

variable {c : Context} {s : CPU} {l : Layout} {v : Input}

private theorem afterGuard (u w : CPU) (fr : frame w = frame u)
    (pos : w.pc = c.base + 1366#64) (sp : u.reg 2 = (stack s).body)
    (mem : u.mem = stackMemory s) : Waiting c s true w :=
  ⟨pos,(congrArg Frame.stack fr).trans sp,(congrArg Frame.mem fr).trans mem⟩

theorem Loaded.short (r : Loaded c s) (h : Entry l v s)
    (small : v.capacity < required v.commitments.size) :
    Path c s (front s) (guarded s) ∧ Waiting c s true (guarded s) := by
  obtain ⟨path,pos⟩ := r.guard h
  rw [if_pos small] at pos
  obtain ⟨_,sp,mem,_,rest⟩ :=
    start_effect .cell s
  have n : (started s).reg 24 = listCount s := rest.2.2.2.2.2.2
  have fr := guard_frame (started s) (n.symm ▸ h.fits)
  change frame (guarded s) = frame (started s) at fr
  exact ⟨path,afterGuard (started s) (guarded s) fr pos sp mem⟩

attribute [local irreducible] compared

theorem Loaded.mismatchPath (r : Loaded c s) (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (bad : ¬ Counts.Matches v) (g : Grants c s) :
    Path c s (Entrance.screen s) (compared s).1 ∧ Waiting c s false (compared s).1 := by
  obtain ⟨pos,fr,_⟩ := h.compare space
  rw [if_neg bad,r.pc] at pos
  exact ⟨r.screen h space g,pos,congrArg Frame.stack fr,congrArg Frame.mem fr⟩

#print axioms Loaded.short
#print axioms Loaded.mismatchPath
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks
