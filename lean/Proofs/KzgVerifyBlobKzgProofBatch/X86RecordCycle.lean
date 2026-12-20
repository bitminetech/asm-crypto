import Proofs.KzgVerifyBlobKzgProofBatch.X86RecordFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : Cpu}

structure Current (l : Caller.Layout) (v : Input) (entry s : Cpu) : Prop where
  stack : s.regs.get .rsp = (frame entry).body
  tables : Tables l v s
  inputs : Caller.Contents l v (Crypto.X86_64.byteView s.mem)

theorem Current.advance (h : Current l v entry s) (a : Movement ctx l v entry s t)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Current l v entry t :=
  ⟨a.stable.trans h.stack,a.tables h.tables space h.stack,a.progress.inputs space held h.inputs⟩

structure Cycle (ctx : Context) (l : Caller.Layout) (v : Input) (entry : Cpu) (i : Nat)
    (s : Cpu) : Prop extends Current l v entry s where
  pc : s.rip = ctx.base + BitVec.ofNat 64 (x86Site .transcript).offset
  index : (Loops.index s).toNat = i
  ptr : Cursor.cursor s = (Transcript.record (l.scratch v) v.blobs.size i).base

theorem Current.begin (d : Current l v entry s) (h : Header.Start ctx.profile ctx.base ctx.adx ctx.auth s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v) :
    Cycle ctx l v entry 0 (Header.out s) := by
  have ready : Crypto.Kzg.BatchImages.Workspace.Ready (l.scratch v) v.capacity v.blobs.size := valid.ready
  have m := headerMovement h space held d.stack ready
  obtain ⟨_,pc,sp,_,ram⟩ := h.toEntry.result ready
  refine ⟨d.advance m space held,?_,?_,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [Loops.index,Loops.addr,byteView_read64,sp,ram,show (80 : Val) = 80#64 by rfl,StackSlots.same];rfl
  · rw [Cursor.cursor,Cursor.atStack,byteView_read64,sp,ram,StackSlots.other,StackSlots.same]
    · exact Transcript.record_base _ _ 0
    · intro j
      have := j.isLt
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega

theorem cursorAfter (h : Cursor.Exit ctx.profile ctx.base (l.scratch v) v.blobs.size i ctx.adx ctx.auth s) :
    Cursor.cursor (Cursor.next s) = (Transcript.record (l.scratch v) v.blobs.size (i+1)).base := by
  refine Eq.trans ?_ h.run.2.2
  rw [Cursor.next,Loops.advance _ _ h.jump.live h.jump.canonicalPC,Loops.increased _ h.jump.live]
  generalize Cursor.updated s = w
  simp only [Cursor.cursor,Cursor.atStack,Loops.addr,byteView_read64,byteView_write64]
  apply StackSlots.other
  intro j
  have := j.isLt
  change 8 ≤ (88#64 + BitVec.ofNat 64 j.val - 80#64).toNat
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Cycle.step (d : Cycle ctx l v entry i s)
    (turn : Turn ctx (l.buffers v) v i time s row u)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Cycle ctx l v entry (i+1) (Cursor.next u) := by
  have next := turn.exit.jump.state turn.lt
  exact ⟨d.toCurrent.advance (turn.movement space held d.stack) space held,next.1,next.2.2.2,
    cursorAfter turn.exit⟩

theorem Reached.cycle {start : Nat} (past : Reached ctx (l.buffers v) v start base i time s)
    (first : Cycle ctx l v entry 0 base)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Cycle ctx l v entry i s := by
  induction past with
  | first => exact first
  | step _ turn ih => exact ih.step turn space held

#print axioms Current.advance
#print axioms Current.begin
#print axioms cursorAfter
#print axioms Cycle.step
#print axioms Reached.cycle
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
