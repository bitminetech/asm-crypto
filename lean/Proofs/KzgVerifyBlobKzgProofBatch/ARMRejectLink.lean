import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectRestore

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}

open Crypto.Kzg.BatchImages.ARM64 (frameBase)

theorem Reached.linkSlot (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (turn : Turn ctx v (l.buffers v) i s row u check)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) :
    u.mem.read64 (frameBase .blob u + 8#64) = entry.readReg64 .lr := by
  have bounds := Initialize.split h.space.room
  have stack := past.stack (first_stack start ptr)
  have held := (past.effect h start ptr).trans
    ((turn.effect h.space stack ptr).unpublished h.space bounds)
  have link := Caller.savedWord held.saved bounds.savedValid 8 (by decide)
  have base : frameBase .blob u = entry.sp - 96#64 := by
    change u.sp + 80#64 = entry.sp - 96#64
    rw [turn.stack stack,ptr]
    change entry.sp - 176#64 - 0#64 + 80#64 = _
    bv_omega
  rw [base]
  exact link.trans (Entrance.savedLink entry)

#print axioms Reached.linkSlot
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
