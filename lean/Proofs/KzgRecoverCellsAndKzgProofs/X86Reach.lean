import Proofs.KzgRecoverCellsAndKzgProofs.X86Prelude
import Proofs.KzgRecoverCellsAndKzgProofs.X86CountEntry

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open BatchResult (required)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Kzg.VerifyBlobKzgProofBatch
variable {l : Layout} {v : Input} {s t : Cpu} {c : Context}

structure Reach (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  enough : required 0 ≤ v.capacity
  advance : Allowed c .advance (guarded s)
  counts : Counts c (pending s)
  stop : route v ≠ .proceed → Denial c (route v) (Gate.runChecks (pending s))
  below : canonical (c.base + 1394#64) = true
  above : canonical (c.base + 1414#64) = true
  target : canonical (c.base + 1339#64) = true

theorem Reach.path (h : Reach c l v s) : Path c s (prelude s) (pending s) := by
  have g := h.loaded.guard h.entry
  have pos : (guarded s).rip = c.base + BitVec.ofNat 64 (offset .advance) := by
    rw [h.entry.branch.1,if_neg (Nat.not_lt.mpr h.enough),h.loaded.pc]
    rfl
  exact g.append (step .advance pos (keep g h.loaded.image) h.advance)

attribute [local irreducible] pending guarded

theorem Reach.stack (h : Reach c l v s) : (pending s).regs.get .rsp = (Entrance.stack s).body :=
  congrArg Registers.top (h.entry.checked h.enough).2.1

theorem savedLink (s : Cpu) :
    (spilled s).readSize .q (s.regs.get .rsp) = (stackMemory .recover s).readSize .q (s.regs.get .rsp) := by
  have same := StackSlots.other (byteView (stackMemory .recover s)) ((Entrance.stack s).body)
    0#64 88#64 (loadCount (guarded s)) (by
      intro i
      have small := i.isLt
      simp only [BitVec.sub_zero,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
  have top : (Entrance.stack s).body + 88#64 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
  rw [BitVec.add_zero,top] at same
  rw [spilled,byteView_read64,byteView_write64,byteView_read64]
  exact same

theorem Reach.stage (h : Reach c l v s) : CountStage c v l.cells.area.base (pending s) := by
  have init : Gate.Entry v c.base l.cells.area.base (pending s) := by
    rw [← h.loaded.pc]
    exact h.entry.countEntry h.enough (by rw [h.loaded.pc];exact c.mismatch) (by rw [h.loaded.pc];exact h.below) (by rw [h.loaded.pc];exact h.above)
  refine ⟨init,keep h.path h.loaded.image,h.counts,h.enough,h.stop,h.target,?_⟩
  have top : (Entrance.stack s).body + locals .recover + 48#64 = s.regs.get .rsp := by
    change s.regs.get .rsp - 88#64 + 40#64 + 48#64 = _
    bv_omega
  rw [h.stack,top,(h.entry.checked h.enough).2.2.2.1,savedLink]
  exact h.entry.link

#print axioms Reach.path
#print axioms Reach.stack
#print axioms savedLink
#print axioms Reach.stage
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
