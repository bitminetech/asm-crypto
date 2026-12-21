import Proofs.KzgRecoverCellsAndKzgProofs.ARMPrelude
import Proofs.KzgRecoverCellsAndKzgProofs.ARMCountEntry

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)
open Crypto.HMACSHA256.ARM64 (frameMem)
variable {l : Layout} {v : Input} {s t : State} {c : Context}

structure Reach (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  enough : required 0 ≤ v.capacity
  advance : Allowed c .advance (guarded s)
  counts : Counts c (pending s)
  stop : route v ≠ .proceed → Denial c (route v) (Gate.runChecks (pending s))

theorem Reach.path (h : Reach c l v s) : Path c s (prelude s) (pending s) := by
  have g := h.loaded.guard h.entry
  have pos : (guarded s).pc = c.base + BitVec.ofNat 64 (offset .advance) := by
    rw [h.entry.branch.1,if_neg (Nat.not_lt.mpr h.enough),h.loaded.pc]
    rfl
  exact g.append (step .advance pos (keep g h.loaded.image) h.advance)

attribute [local irreducible] pending guarded

theorem Reach.stack (h : Reach c l v s) : (pending s).sp = (Entrance.stack s).body :=
  congrArg Registers.top (h.entry.checked h.enough).2.1


theorem Reach.stage (h : Reach c l v s) : CountStage c v l.cells.area.base (pending s) := by
  have init : Gate.Entry v c.base l.cells.area.base (pending s) := by
    rw [← h.loaded.pc]
    exact h.entry.countEntry h.enough
  refine ⟨init,keep h.path h.loaded.image,h.counts,h.enough,h.stop,?_⟩
  unfold ExitTrace.Readable frameBase
  rw [h.stack,(h.entry.checked h.enough).2.2.2]
  exact ⟨by change ((s.sp - 96#64 &&& 15#64) == 0#64) = true;rw [h.entry.frame.aligned];rfl,
    h.entry.frame.read⟩

#print axioms Reach.path
#print axioms Reach.stack
#print axioms Reach.stage
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
