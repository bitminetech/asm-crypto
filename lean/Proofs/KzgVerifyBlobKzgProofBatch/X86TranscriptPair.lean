import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptRun

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


inductive Reached (ctx : Context) (w : Buffers) (v : Input) (start : Nat) (entry : Cpu) :
    Nat → Nat → Cpu → Prop where
  | first : Reached ctx w v start entry 0 start entry
  | step {i time s row u} (prior : Reached ctx w v start entry i time s)
      (walk : Turn ctx w v i time s row u) :
    Reached ctx w v start entry (i+1) (advanceTime time s row u) (Cursor.next u)

structure Support (ctx : Context) (w : Buffers) (v : Input) (start : Nat) (entry : Cpu) where
  valid : w.Valid v
  guard : ∀ {i time s}, Reached ctx w v start entry i time s → Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s
  calls : ∀ {i time s}, Reached ctx w v start entry i time s → ∀ lt : i < v.blobs.size,
    Sites ctx (w.layout v i).row w.commitments w.proofs (valid.key lt) (valid.proof lt) (tested s)
  resume : ∀ {i time s row u}, Reached ctx w v start entry i time s → ∀ lt : i < v.blobs.size,
    Body ctx (w.layout v i).row w.commitments w.proofs (valid.key lt) (valid.proof lt)
      (tested s) (time + (guardLog s).length) row u → Cursor.Exit ctx.profile ctx.base w.scratch v.blobs.size i ctx.adx ctx.auth u

variable {ctx : Context} {w : Buffers} {v : Input} {i time start : Nat} {s t u f entry other : Cpu}
    {a : Batch} {row : RowLog} {trace : Trace}

theorem guard_same (h : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) (k : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth t)
    (stack : PointArgs.sp s = PointArgs.sp t) : guardLog s = guardLog t :=
  (Loops.public_logs .transcript s t h.live k.live (h.pc.trans k.pc.symm) stack).1

theorem Support.progress (h : Support ctx w v start entry) (g : Support ctx w v start other)
    (left : Reached ctx w v start entry i time s) (right : Reached ctx w v start other i time t)
    (stack : PointArgs.sp s = PointArgs.sp t) (lt : i < v.blobs.size) :
    ∃ row u z, Turn ctx w v i time s row u ∧ Turn ctx w v i time t row z := by
  have trace := guard_same (h.guard left) (g.guard right) stack
  have sp := (h.guard left).state.2.1.trans (stack.trans (g.guard right).state.2.1.symm)
  obtain ⟨row,u,z,a,b⟩ := (h.calls left lt).pair (g.calls right lt) sp (time + (guardLog s).length)
  rw [trace] at b
  exact ⟨row,u,z,⟨h.valid,lt,h.guard left,a,h.resume left lt a⟩,
    g.valid,lt,g.guard right,b,g.resume right lt b⟩

theorem Support.walk (h : Support ctx w v start entry) (g : Support ctx w v start other)
    (left : Reached ctx w v start entry i time s) (right : Reached ctx w v start other i time t)
    (stack : PointArgs.sp s = PointArgs.sp t) (n : Nat) (remaining : i+n = v.blobs.size) :
    ∃ trace u z, Run ctx w v i time s trace u ∧ Run ctx w v i time t trace z := by
  induction n generalizing i time s t with
  | zero =>
    have eq : i = v.blobs.size := by omega
    have trace := guard_same (h.guard left) (g.guard right) stack
    refine ⟨_,_,tested t,.stop eq (h.guard left),?_⟩
    rw [trace]
    exact .stop eq (g.guard right)
  | succ n ih =>
    have front := guard_same (h.guard left) (g.guard right) stack
    obtain ⟨log,u,z,a,b⟩ := h.progress g left right stack (by omega)
    have last := a.exit.trace b.exit (a.stack.1.trans (stack.trans b.stack.1.symm))
    have next := a.stack.2.trans (stack.trans b.stack.2.symm)
    have eq : advanceTime time s log u = advanceTime time t log z := by
      rw [advanceTime,advanceTime,front,last]
    have right' := Reached.step right b
    rw [← eq] at right'
    obtain ⟨xs,c,d,first,second⟩ := ih (.step left a) right' next (by omega)
    refine ⟨_,c,d,.more a first,?_⟩
    rw [eq] at second
    rw [front,last]
    exact .more b second

structure Complete (ctx : Context) (w : Buffers) (v : Input) (a : Batch) (start : Nat)
    (entry : Cpu) (trace : Trace) (u : Cpu) : Prop where
  run : Run ctx w v 0 start entry trace u
  cost : trace.steps ≤ limit v.blobs.size
  pc : u.rip = ctx.base + 672#64
  stack : PointArgs.sp u = PointArgs.sp entry
  rows : Rows v w.scratch (byteView u.mem) v.blobs.size a
  encoded : Crypto.HMACSHA256.EncodedByteList (byteView u.mem)
    (Transcript.work w.scratch v.blobs.size).base (Transcript.request a)

theorem Run.finish (h : Run ctx w v 0 start entry trace u)
    (ready : Transcript.Progress v w.scratch (byteView entry.mem) a 0) :
    Complete ctx w v a start entry trace u := by
  obtain ⟨endState,pc,sp⟩ := h.complete ready
  exact ⟨h,h.bound,pc,sp,endState.rows,endState.written.complete⟩

theorem Support.pair (h : Support ctx w v start entry) (g : Support ctx w v start other)
    (stack : PointArgs.sp entry = PointArgs.sp other)
    (left : Transcript.Progress v w.scratch (byteView entry.mem) a 0)
    (right : Transcript.Progress v w.scratch (byteView other.mem) a 0) :
    ∃ trace u z, Complete ctx w v a start entry trace u ∧ Complete ctx w v a start other trace z := by
  obtain ⟨trace,u,z,one,two⟩ := h.walk g .first .first stack v.blobs.size (by omega)
  exact ⟨trace,u,z,one.finish left,two.finish right⟩

#print axioms guard_same
#print axioms Support.progress
#print axioms Support.walk
#print axioms Run.finish
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
