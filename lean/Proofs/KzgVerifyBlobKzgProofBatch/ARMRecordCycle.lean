import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : State}

structure Current (l : Caller.Layout) (v : Input) (entry s : State) : Prop where
  stack : s.sp = (frame entry).body
  tables : Tables l v s
  inputs : Caller.Contents l v s.mem

theorem Current.advance (h : Current l v entry s) (a : Movement ctx l v entry s t)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Current l v entry t :=
  ⟨a.stable.trans h.stack,a.tables h.tables space h.stack,a.progress.inputs space held h.inputs⟩

structure Cycle (ctx : Context) (l : Caller.Layout) (v : Input) (entry : State) (i : Nat)
    (s : State) : Prop extends Current l v entry s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (armSite .transcript).offset
  index : (s.readReg64 .x26).toNat = i
  ptr : s.readReg64 .x28 = (Transcript.record (l.scratch v) v.blobs.size i).base

theorem Current.begin (d : Current l v entry s) (h : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v) :
    Cycle ctx l v entry 0 (Header.out s) := by
  have ready : Crypto.Kzg.BatchImages.Workspace.Ready (l.scratch v) v.capacity v.blobs.size := valid.ready
  have m := headerMovement h space held ready
  obtain ⟨ptr,idx,_,pc,_,_,_⟩ := h.toEntry.result ready
  refine ⟨d.advance m space held,?_,?_,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [idx];rfl
  · exact ptr.trans (Transcript.record_base _ _ 0)

theorem Cycle.step (d : Cycle ctx l v entry i s)
    (turn : Turn ctx (l.buffers v) v i time s row u)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Cycle ctx l v entry (i+1) (Cursor.next u) := by
  have next := turn.exit.jump.state turn.lt
  exact ⟨d.toCurrent.advance (turn.movement space held d.stack) space held,next.1,next.2.2.2,
    turn.exit.run.2.2⟩

theorem Reached.cycle {start : Nat} (past : Reached ctx (l.buffers v) v start base i time s)
    (first : Cycle ctx l v entry 0 base)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Cycle ctx l v entry i s := by
  induction past with
  | first => exact first
  | step _ turn ih => exact ih.step turn space held

#print axioms Current.advance
#print axioms Current.begin
#print axioms Cycle.step
#print axioms Reached.cycle
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
