import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationTables
import Proofs.KzgVerifyBlobKzgProofBatch.X86Initial

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {parent : Crypto.Baseline.BorrowScope}

theorem Tables.test (d : Tables l v s)
    (guard : Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) :
    Tables l v (testState s) := by
  apply d.keep (test_preserves (ctx := ctx) guard)
  intro off _
  unfold testState
  rw [guard.state.2.2.1]
  exact congrArg (fun p => s.mem.readSize .q (p + BitVec.ofNat 64 off)) guard.state.2.1

theorem Tables.nextRow (d : Tables l v s) (turn : Turn ctx v (l.buffers v) i s row u .proof)
    (zero : u.regs.get .rax = 0)
    (resume : Resume ctx v (l.buffers v) i u)
    (space : Caller.Space l v (frame entry)) (stack : s.regs.get .rsp = ctx.stack + 8#64)
    (ptr : ctx.stack = (frame entry).child) :
    Tables l v (backState (next .proof ctx.base u)) := by
  have body : s.regs.get .rsp = (frame entry).body := by
    rw [stack,ptr]
    change (frame entry).body - 8#64 + 8#64 = _
    rw [BitVec.sub_add_cancel]
  have kept := turn.effect space stack ptr
  have full : Caller.Effect l v (frame entry) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView (next .proof ctx.base u).mem) := by
    rw [(resume.gate.run zero).2.2]
    exact kept
  have regs := turn.preserves.trans (Preserves.next .proof ctx.base u)
  have same := (gateStack .proof ctx.base u).trans ((turn.stack stack).trans stack.symm)
  exact (d.effect regs space body same full).jump (ctx := ctx) resume.jump

theorem Reached.tables (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup (Initial.records ctx parent) l v entry)
    (start : Launch (Initial.records ctx parent) l v entry)
    (columns : Columns l v (Initialize.first entry)) (ptr : ctx.stack = (frame entry).child) : Tables l v s := by
  induction past with
  | first => exact ⟨start.args,columns⟩
  | step past turn ok resume ih =>
    exact ih.nextRow turn ok resume h.space (past.stack (first_stack start ptr)) ptr

theorem Reached.cursor (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup (Initial.records ctx parent) l v entry)
    (start : Launch (Initial.records ctx parent) l v entry)
    (columns : Columns l v (Initialize.first entry)) (ptr : ctx.stack = (frame entry).child) :
    Initialize.Cursor (Initial.records ctx parent) l v entry i s := by
  refine ⟨(past.tables h start columns ptr).positions,?_,past.contents h start ptr,
    past.guard start.guard⟩
  exact (past.stack (first_stack start ptr)).trans ((first_stack start ptr).symm.trans start.stack)

theorem Run.tables (run : Run ctx v (l.buffers v) i s trace t k)
    (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup (Initial.records ctx parent) l v entry)
    (start : Launch (Initial.records ctx parent) l v entry)
    (columns : Columns l v (Initialize.first entry)) (ptr : ctx.stack = (frame entry).child)
    (accepted : k = none) : Tables l v t := by
  induction run with
  | stop _ guard => exact (past.tables h start columns ptr).test (ctx := ctx) guard
  | fail => cases accepted
  | more turn ok gate jump valid free rest ih =>
    exact ih (.step past turn ok ⟨gate,jump,valid,free⟩) accepted

#print axioms Tables.test
#print axioms Tables.nextRow
#print axioms Reached.tables
#print axioms Reached.cursor
#print axioms Run.tables
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
