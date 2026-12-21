import Proofs.KzgVerifyCellKzgProofBatch.RISCVChain

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.RISCV64 (startCode start_effect guardPC listCount)
open Crypto.Kzg.BatchResult (required)
open CountChecks (checks Frame frame)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

structure Loaded (c : Context) (s : CPU) : Prop where
  pc : s.pc = c.base
  image : Installed c s
  save : Allowed c .save s
  gate : Allowed c .capacity (started s)

structure Grants (c : Context) (s : CPU) : Prop where
  advance : Allowed c .advanceWork (guarded s)
  counts : ∀ k t, frame t = frame (beginChecks s) →
    t.pc = c.base + checks.enter k → Allowed c (.compare k) t

variable {c : Context} {s : CPU} {l : Layout} {v : Input}

theorem Loaded.guard (r : Loaded c s) (h : Entry l v s) :
    Path c s (front s) (guarded s) ∧
    (guarded s).pc = c.base + (if v.capacity < required v.commitments.size then 1366#64 else 62#64) := by
  obtain ⟨pc,_,mem,_,rest⟩ :=
    start_effect .cell s
  have count : (started s).reg 24 = listCount s := rest.2.2.2.2.2.2
  have cap : (capacity (started s)).toNat = v.capacity := by
    unfold capacity started
    rw [mem,rest.2.2.2.2.1]
    exact h.cap
  have fit : CountFits ((started s).reg 24) := count.symm ▸ h.fits
  change (started s).pc = _ at pc
  have pos : (guarded s).pc = (started s).pc +
      (if (capacity (started s)).toNat < required ((started s).reg 24).toNat then 1320#64 else 16#64) := by
    rw [guarded,guard_effect _ fit]
    rfl
  rw [r.pc] at pc
  have first : Path c s (observations (startCode .cell) s) (started s) :=
    step .save (by simpa [offset] using r.pc) r.image r.save
  have second : Path c (started s) (observations guardOps (started s)) (guarded s) :=
    step .capacity pc (keep first r.image) r.gate
  refine ⟨first.append second,?_⟩
  rw [pc,count,h.count,cap,BitVec.add_assoc] at pos
  split at pos <;> rename_i cond
  · rw [if_pos cond]
    exact pos
  · rw [if_neg cond]
    exact pos

attribute [local irreducible] beginChecks

theorem Loaded.screen (r : Loaded c s) (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (g : Grants c s) :
    Path c s (Entrance.screen s) (compared s).1 := by
  obtain ⟨frontPath,pc⟩ := r.guard h
  rw [if_neg (Nat.not_lt_of_le space)] at pc
  obtain ⟨pos,fr⟩ := h.beginChecks_effect space
  have valid : CountChecks.Valid v (stack s).body l.ptr (frame (beginChecks s)) :=
    fr.symm ▸ h.valid
  have inc : Path c (guarded s) (observations [advance] (guarded s)) (beginChecks s) := by
    unfold beginChecks next
    have path := step .advanceWork pc (keep frontPath r.image)
    have passed := path g.advance
    unfold guarded started at passed
    exact passed
  have initial := frontPath.append inc
  rw [r.pc] at pos
  have path := compare (l := l) valid pos (keep initial r.image) g.counts
  rw [← r.pc] at path
  exact initial.append path

theorem Loaded.prefixPath (r : Loaded c s) (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (same : Counts.Matches v)
    (g : Grants c s) (ptrs : Allowed c .pointers (compared s).1) :
    Path c s (prefixLog s) (beforeCall s) := by
  have path := r.screen h space g
  have pos := (h.compare space).1
  rw [r.pc,if_pos same] at pos
  have last := step .pointers pos (keep path r.image) ptrs
  exact path.append last

#print axioms Loaded.guard
#print axioms Loaded.screen
#print axioms Loaded.prefixPath
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks
