import Proofs.KzgVerifyCellKzgProofBatch.Frame
import Proofs.KzgVerifyCellKzgProofBatch.ARMReject
import Proofs.KzgBatchImages.ARMShortReturn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Kzg.BatchImages.ARM64
open Crypto.Kzg.BatchResult (required)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)

def stack (s : State) : Stack := ⟨s.sp,240,0,3856⟩

structure Entry (l : Layout) (v : Input) (s : State) : Prop where
  space : l.Space v (stack s)
  data : l.Contents v s.mem
  settings : s.readReg64 .x0 = l.settings
  keys : s.readReg64 .x1 = l.commitments.area.base
  indices : s.readReg64 .x2 = l.indices.area.base
  cells : s.readReg64 .x3 = l.cells.area.base
  proofs : s.readReg64 .x4 = l.proofs.area.base
  work : s.readReg64 .x5 = l.work
  result : s.readReg64 .x6 = l.result
  frame : ShortFrame .cell s
  read : ∀ i p, (l.source i).Contains p → (frameMem s 96).canRead p 1 = true

variable {l : Layout} {v : Input} {s : State}

theorem split (fit : (stack s).fits) : Caller.Split (stack s) 144 96 :=
  Caller.splitFrame fit rfl

theorem saved (fit : (stack s).fits) :
    Layout.StackOnly (stack s) s.mem (frameMem s 96) := by
  apply Layout.StackOnly.of_region (split fit).savedValid (split fit).savedIn
  intro q away
  exact writeWords_outside _ _ _ 12 q away

theorem Entry.contents (h : Entry l v s) : l.Contents v (frameMem s 96) :=
  h.space.transport h.data (saved h.space.room)

theorem Entry.count (h : Entry l v s) : (listCount s).toNat = v.commitments.size := by
  rw [listCount,h.keys]
  exact (h.space.transport h.data (saved h.space.room)).commitments.countField

theorem Entry.fits (h : Entry l v s) : CountFits (listCount s) := by
  rw [CountFits,h.count]
  exact h.space.valid.commitments.extent

theorem Entry.cap (h : Entry l v s) : entryCap .cell s = v.capacity := by
  change ((frameMem s 96).read64 (s.readReg64 .x5)).toNat = _
  rw [h.work]
  exact h.contents.size

theorem Entry.short (h : Entry l v s) (small : v.capacity < required v.commitments.size) :
    Returned .cell s (reference v) :=
  cell_short_return s v h.frame h.cap.symm h.count.symm h.fits small

#print axioms Entry.contents
#print axioms Entry.short
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
