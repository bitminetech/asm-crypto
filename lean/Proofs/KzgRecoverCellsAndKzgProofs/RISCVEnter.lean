import Proofs.KzgRecoverCellsAndKzgProofs.Frame
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReject
import Proofs.KzgBatchImages.RISCVShortReturn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Kzg.BatchImages.RISCV64
open Crypto.Kzg.BatchResult (required)
open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def stack (s : CPU) : Stack := ⟨s.reg 2,128,0,2592⟩

structure Entry (l : Layout) (v : Input) (s : CPU) : Prop where
  space : l.Space v (stack s)
  data : l.Contents v s.mem
  settings : s.reg 10 = l.settings
  indices : s.reg 11 = l.indices.area.base
  cells : s.reg 12 = l.cells.area.base
  work : s.reg 13 = l.work
  result : s.reg 14 = l.result
  proofs : s.reg 15 = l.proofs

variable {l : Layout} {v : Input} {s : CPU}

theorem split (fit : (stack s).fits) : Caller.Split (stack s) 16 112 :=
  Caller.splitFrame fit rfl

theorem saved (fit : (stack s).fits) :
    Layout.StackOnly (stack s) s.mem (stackMemory s) := by
  apply Layout.StackOnly.of_region (split fit).savedValid (split fit).savedIn
  intro q away
  exact writeWords_outside _ _ _ 13 q (Nat.le_trans (by decide : 8 * 13 ≤ 112) away)

theorem Entry.contents (h : Entry l v s) : l.Contents v (stackMemory s) :=
  h.space.transport h.data (saved h.space.room)

theorem Entry.cap (h : Entry l v s) : entryCap .recover s = v.capacity := by
  change ((stackMemory s).read64 (s.reg 13)).toNat = _
  rw [h.work]
  exact h.contents.size

theorem Entry.short (h : Entry l v s) (small : v.capacity < required 0) :
    Returned .recover s (reference v) :=
  recovery_short_return s v h.cap.symm small

#print axioms Entry.contents
#print axioms Entry.short
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
