import Proofs.KzgVerifyCellKzgProofBatch.ARMChain

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.ARM64 (startCode start_effect guardPC listCount)
open Crypto.Kzg.BatchResult (required)
open CountChecks (checks Frame frame)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure Loaded (c : Context) (s : State) : Prop where
  pc : s.pc = c.base
  image : Installed c s
  live : s.status = .Running

variable {c : Context} {s : State} {l : Layout} {v : Input}

theorem Loaded.guard (r : Loaded c s) (h : Entry l v s) :
    Path c s (front s) (guarded s) ∧
    (guarded s).pc = c.base + (if v.capacity < required v.commitments.size then 1872#64 else 84#64) := by
  obtain ⟨health,pc,_,mem,_,_,work,rest⟩ :=
    start_effect .cell s h.frame.align h.frame.aligned h.frame.write h.frame.list
  have count : (started s).readReg64 .x26 = listCount s := rest.2.2.2.2
  have cap : (capacity (started s)).toNat = v.capacity := by
    unfold capacity started
    rw [mem,work]
    exact h.cap
  have fit : CountFits ((started s).readReg64 .x26) := count.symm ▸ h.fits
  change (started s).pc = _ at pc
  have read : (started s).mem.canRead ((started s).readReg64 .x24) 8 = true := by
    unfold started
    rw [mem,work]
    exact h.frame.scratch
  obtain ⟨pos,_,live⟩ := guard_effect (started s) fit read
  rw [r.pc] at pc
  have first : Path c s (decodedEvents (startCode .cell) s) (started s) :=
    step .save (by simpa [offset] using r.pc) r.image (health.trans r.live)
  have second : Path c (started s) (decodedEvents guardOps (started s)) (guarded s) :=
    step .capacity pc (keep first r.image) (live.trans (health.trans r.live))
  refine ⟨first.append second,?_⟩
  rw [pc,count,h.count,cap,BitVec.add_assoc] at pos
  split at pos <;> rename_i cond
  · rw [if_pos cond]
    exact pos
  · rw [if_neg cond]
    exact pos

attribute [local irreducible] beginChecks

theorem Loaded.screen (r : Loaded c s) (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) :
    Path c s (Entrance.screen s) (compared s).1 := by
  obtain ⟨frontPath,pc⟩ := r.guard h
  rw [if_neg (Nat.not_lt_of_le space)] at pc
  obtain ⟨pos,fr⟩ := h.beginChecks_effect space
  have valid : CountChecks.Valid v (stack s).body l.ptr (frame (beginChecks s)) :=
    fr.symm ▸ h.valid
  have running : (beginChecks s).status = .Running := (congrArg Frame.status fr).trans r.live
  have inc : Path c (guarded s) (decodedEvents [advance] (guarded s)) (beginChecks s) := by
    unfold beginChecks next
    have path := step .advanceWork pc (keep frontPath r.image)
    unfold beginChecks next at running
    unfold guarded started at path
    exact path running
  have initial := frontPath.append inc
  rw [r.pc] at pos
  have path := compare (l := l) valid pos (keep initial r.image) running
  rw [← r.pc] at path
  exact initial.append path

theorem Loaded.prefixPath (r : Loaded c s) (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (same : Counts.Matches v) :
    Path c s (prefixLog s) (beforeCall s) := by
  have path := r.screen h space
  have pos := (h.compare space).1
  rw [r.pc,if_pos same] at pos
  have ptrs : Allowed c .pointers (compared s).1 := (h.prepare space same).live.trans r.live
  have last := step .pointers pos (keep path r.image) ptrs
  exact path.append last

#print axioms Loaded.guard
#print axioms Loaded.screen
#print axioms Loaded.prefixPath
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
