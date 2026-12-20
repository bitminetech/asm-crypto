import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : CPU}

structure Current (l : Caller.Layout) (v : Input) (entry s : CPU) : Prop where
  stack : s.reg 2 = (frame entry).body
  tables : Tables l v s
  inputs : Caller.Contents l v s.mem

theorem Current.advance (h : Current l v entry s) (a : Movement ctx l v entry s t)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Current l v entry t :=
  ⟨a.stable.trans h.stack,a.tables h.tables space h.stack,a.progress.inputs space held h.inputs⟩

structure Cycle (ctx : Context) (l : Caller.Layout) (v : Input) (entry : CPU) (i : Nat)
    (s : CPU) : Prop extends Current l v entry s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (rvSite .transcript).offset
  index : (Loops.index .transcript s).toNat = i
  ptr : s.reg 24 = (Transcript.record (l.scratch v) v.blobs.size i).base

theorem Current.begin (d : Current l v entry s) (h : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v) :
    Cycle ctx l v entry 0 (Header.out s) := by
  have ready : Crypto.Kzg.BatchImages.Workspace.Ready (l.scratch v) v.capacity v.blobs.size := valid.ready
  have m := headerMovement h space held d.stack ready
  obtain ⟨ptr,_,_,pc,sp,ram⟩ := h.toEntry.result ready
  refine ⟨d.advance m space held,?_,?_,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc]
    rfl
  · change ((Header.out s).mem.read64 ((Header.out s).reg 2 + 40#64)).toNat = _
    rw [sp,ram,StackSlots.same];rfl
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
