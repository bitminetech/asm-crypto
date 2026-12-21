import Proofs.KzgVerifyCellKzgProofBatch.Frame
import Proofs.KzgVerifyCellKzgProofBatch.RISCVReject
import Proofs.KzgBatchImages.RISCVShortReturn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Kzg.BatchImages.RISCV64
open Crypto.Kzg.BatchResult (required)
open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def stack (s : CPU) : Stack := ⟨s.reg 2,288,0,3776⟩

structure Entry (l : Layout) (v : Input) (s : CPU) : Prop where
  space : l.Space v (stack s)
  data : l.Contents v s.mem
  settings : s.reg 10 = l.settings
  keys : s.reg 11 = l.commitments.area.base
  indices : s.reg 12 = l.indices.area.base
  cells : s.reg 13 = l.cells.area.base
  proofs : s.reg 14 = l.proofs.area.base
  work : s.reg 15 = l.work
  result : s.reg 16 = l.result

variable {l : Layout} {v : Input} {s : CPU}

theorem split (fit : (stack s).fits) : Caller.Split (stack s) 176 112 :=
  Caller.splitFrame fit rfl

theorem saved (fit : (stack s).fits) :
    Layout.StackOnly (stack s) s.mem (stackMemory s) := by
  apply Layout.StackOnly.of_region (split fit).savedValid (split fit).savedIn
  intro q away
  exact writeWords_outside _ _ _ 13 q (Nat.le_trans (by decide : 8 * 13 ≤ 112) away)

theorem Entry.contents (h : Entry l v s) : l.Contents v (stackMemory s) :=
  h.space.transport h.data (saved h.space.room)

theorem Entry.count (h : Entry l v s) : (listCount s).toNat = v.commitments.size := by
  rw [listCount,h.keys]
  exact (h.space.transport h.data (saved h.space.room)).commitments.countField

theorem Entry.fits (h : Entry l v s) : CountFits (listCount s) := by
  rw [CountFits,h.count]
  exact h.space.valid.commitments.extent

theorem Entry.cap (h : Entry l v s) : entryCap .cell s = v.capacity := by
  change ((stackMemory s).read64 (s.reg 15)).toNat = _
  rw [h.work]
  exact h.contents.size

theorem Entry.short (h : Entry l v s) (small : v.capacity < required v.commitments.size) :
    Returned .cell s (reference v) :=
  cell_short_return s v h.cap.symm h.count.symm h.fits small

#print axioms Entry.contents
#print axioms Entry.short
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
