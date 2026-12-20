import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordExit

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
open Crypto.ARM64.Imported (BorrowEnvironment)

variable {start : Nat}

theorem Cycle.resume (d : Cycle ctx l v entry i s) (g : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size s)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (h : Body ctx ((l.buffers v).layout v i).row (l.buffers v).commitments (l.buffers v).proofs
      (valid.key lt) (valid.proof lt) (tested s) (time + (guardLog s).length) row u)
    (a : ExitAccess ctx u) :
    Cursor.Exit ctx.profile ctx.base (l.scratch v) v.blobs.size i u := by
  have m : Movement ctx l v entry s (tested s) := testMovement g
  have front := d.toCurrent.advance m space held
  obtain ⟨t,z,w,key,point,value,_,proof⟩ := h.path
  have first := front.advance (key.movement space held rfl) space held
  have next := first.advance (point.movement space held rfl first.stack) space held
  have last := next.advance (value.movement space held rfl next.stack) space held
  exact proof.exit last valid lt space held a

theorem Reached.live (past : Reached ctx (l.buffers v) v start base i time s) (initial : base.status = .Running) :
    s.status = .Running := by
  cases past with
  | first => exact initial
  | step _ turn =>
    rw [Cursor.next,Loops.advance]
    exact turn.exit.jump.live

structure AccessPlan (ctx : Context) (l : Caller.Layout) (v : Input) (start : Nat) (base : State) where
  valid : (l.buffers v).Valid v
  test : ∀ {i time s}, Reached ctx (l.buffers v) v start base i time s → GuardAccess ctx s
  rowAccess : ∀ {i time s}, Reached ctx (l.buffers v) v start base i time s →
    i < v.blobs.size → RowAccess ctx l v i (tested s)
  back : ∀ {i time s row u}, Reached ctx (l.buffers v) v start base i time s → ∀ lt : i < v.blobs.size,
    Body ctx ((l.buffers v).layout v i).row (l.buffers v).commitments (l.buffers v).proofs
      (valid.key lt) (valid.proof lt) (tested s) (time + (guardLog s).length) row u →
    ExitAccess ctx u

def AccessPlan.support (p : AccessPlan ctx l v start base)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (initial : Cycle ctx l v entry 0 base) (live : base.status = .Running) :
    Support ctx (l.buffers v) v start base := by
  have guard {i time s} (past : Reached ctx (l.buffers v) v start base i time s) :
      Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size s :=
    (past.cycle initial space held).guard space p.valid (p.test past) (past.live live)
  refine ⟨p.valid,guard,?_,?_⟩
  · intro i time s past lt
    exact (past.cycle initial space held).sites (guard past) space held p.valid lt (p.rowAccess past lt)
  · intro i time s row u past lt body
    exact (past.cycle initial space held).resume (guard past) space held p.valid lt body (p.back past lt body)

def AccessPlan.setup (p : AccessPlan ctx l v (time + 16) (Header.out s))
    (d : Current l v entry s) (h : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Header.Setup ctx (l.buffers v) v time s :=
  ⟨h,p.support space held (d.begin h space held p.valid) ((h.toEntry.result p.valid.ready).2.2.2.2.2.1.trans h.live)⟩

theorem headerFrame {a : Batch} (d : Current l v entry s) (h : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v)
    (finished : Header.Complete ctx (l.buffers v) v a time s xs trace u) :
    Movement ctx l v entry s u := by
  have m := headerMovement h space held valid.ready
  exact m.trans (finished.records.run.movement space held (m.stable.trans d.stack))

#print axioms Cycle.resume
#print axioms Reached.live
#print axioms AccessPlan.support
#print axioms AccessPlan.setup
#print axioms headerFrame
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
