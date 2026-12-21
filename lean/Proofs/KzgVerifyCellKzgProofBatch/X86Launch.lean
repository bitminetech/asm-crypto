import Proofs.KzgVerifyCellKzgProofBatch.X86Chain

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64 (startCode start_effect guardPC listCount)
open Crypto.Kzg.BatchResult (required)
open CountChecks (checks Frame frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

structure Loaded (c : Context) (s : Cpu) : Prop where
  pc : s.rip = c.base
  image : Installed c s
  save : Allowed c .save s
  gate : Allowed c .capacity (started s)

structure Grants (c : Context) (s : Cpu) : Prop where
  advance : Allowed c .advanceWork (guarded s)
  counts : ∀ k t, frame t = frame (beginChecks s) →
    t.rip = c.base + checks.enter k → Allowed c (.compare k) t

variable {c : Context} {s : Cpu} {l : Layout} {v : Input}

theorem Loaded.guard (r : Loaded c s) (h : Entry l v s) :
    Path c s (front s) (guarded s) ∧
    (guarded s).rip = c.base + (if v.capacity < required v.commitments.size then 2345#64 else 67#64) := by
  obtain ⟨ok,pc,_,mem,_,rest⟩ :=
    start_effect .cell s h.live
  have count : (started s).regs.get .rax = listCount s := rest.2.1
  have cap : (capacity (started s)).toNat = v.capacity := by
    unfold capacity started
    rw [mem,rest.1]
    exact h.cap
  have fit : CountFits ((started s).regs.get .rax) := count.symm ▸ h.fits
  change (started s).rip = _ at pc
  have pos := (guard_effect (started s) ok fit (by rw [pc,BitVec.add_assoc]; exact h.target)).1
  rw [r.pc] at pc
  have first : Path c s (rangeEvents (startCode .cell) s) (started s) :=
    step .save (by simpa [offset] using r.pc) r.image r.save
  have second : Path c (started s) (rangeEvents guardOps (started s)) (guarded s) :=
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
  have inc : Path c (guarded s) (rangeEvents [advance] (guarded s)) (beginChecks s) := by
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
  have can : canonical (s.rip + 2352#64) = true := by rw [r.pc]; exact c.mismatch
  have pos := (h.compare space can).1
  rw [r.pc,if_pos same] at pos
  have last := step .pointers pos (keep path r.image) ptrs
  exact path.append last

#print axioms Loaded.guard
#print axioms Loaded.screen
#print axioms Loaded.prefixPath
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
