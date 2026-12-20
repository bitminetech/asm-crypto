import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptBody

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


def tested (s : Cpu) := Crypto.ChaCha20.X86_64.execute (Loops.test .transcript) s
def guardLog (s : Cpu) : Events := Crypto.Kzg.CellChallenge.X86_64.eventsFor (Loops.test .transcript) s

inductive Trace where
  | stop (guard : Events)
  | more (guard : Events) (row : RowLog) (exit : Events) (tail : Trace)

def Trace.steps : Trace → Nat
  | .stop guard => guard.length
  | .more guard row exit rest => guard.length + row.duration + exit.length + rest.steps

def limit (remaining : Nat) := (rowBound + 6) * remaining + 3

structure Turn (ctx : Context) (w : Buffers) (v : Input) (i time : Nat) (s : Cpu)
    (row : RowLog) (u : Cpu) : Prop where
  valid : w.Valid v
  lt : i < v.blobs.size
  guard : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s
  body : Body ctx (w.layout v i).row w.commitments w.proofs (valid.key lt) (valid.proof lt)
    (tested s) (time + (guardLog s).length) row u
  exit : Cursor.Exit ctx.profile ctx.base w.scratch v.blobs.size i ctx.adx ctx.auth u

def advanceTime (time : Nat) (s : Cpu) (row : RowLog) (u : Cpu) :=
  time + (guardLog s).length + row.duration + (Cursor.log u).length

inductive Run (ctx : Context) (w : Buffers) (v : Input) :
    Nat → Nat → Cpu → Trace → Cpu → Prop where
  | stop {i time s} (atEnd : i = v.blobs.size) (guard : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) :
    Run ctx w v i time s (.stop (guardLog s)) (tested s)
  | more {i time s row u rest f} (turn : Turn ctx w v i time s row u)
      (tail : Run ctx w v (i+1) (advanceTime time s row u) (Cursor.next u) rest f) :
    Run ctx w v i time s (.more (guardLog s) row (Cursor.log u) rest) f

variable {ctx : Context} {w : Buffers} {v : Input} {i time : Nat} {s t u f : Cpu} {a : Batch}
    {row : RowLog} {trace : Trace}

theorem Turn.stack (h : Turn ctx w v i time s row u) :
    PointArgs.sp u = PointArgs.sp s ∧ PointArgs.sp (Cursor.next u) = PointArgs.sp s := by
  have done := h.body.result.2.trans h.guard.state.2.1
  refine ⟨done,?_⟩
  have stack : PointArgs.sp (Cursor.updated u) = PointArgs.sp u := by
    rw [Cursor.effect u h.exit.live];rfl
  exact (h.exit.jump.state h.lt).2.1.trans (stack.trans done)

theorem Turn.step (h : Turn ctx w v i time s row u)
    (before : Transcript.Progress v w.scratch (byteView s.mem) a i) :
    Transcript.Progress v w.scratch (byteView (Cursor.next u).mem) a (i+1) := by
  have pre : Transcript.Progress v w.scratch (byteView (tested s).mem) a i := by
    rw [tested,h.guard.state.2.2.1];exact before
  exact (pre.step h.valid.ready h.lt h.body.result.1).keep h.valid.ready h.exit.run.2.1

theorem guard_count (s : Cpu) : (guardLog s).length = 3 := by rfl
theorem exit_count (s : Cpu) : (Cursor.log s).length = 3 := by rfl

theorem Run.bound (h : Run ctx w v i time s trace f) : trace.steps ≤ limit (v.blobs.size - i) := by
  induction h with
  | stop eq _ => rw [Trace.steps,guard_count,eq,Nat.sub_self,limit,Nat.mul_zero,Nat.zero_add]
  | @more i time s row u rest f h _ ih =>
    have lt := h.lt
    have b := h.body.bound
    unfold limit at ih ⊢
    rw [Trace.steps,guard_count,exit_count,show v.blobs.size - i = v.blobs.size-(i+1)+1 by omega,Nat.mul_succ]
    omega

theorem Run.complete (h : Run ctx w v i time s trace f)
    (before : Transcript.Progress v w.scratch (byteView s.mem) a i) :
    Transcript.Progress v w.scratch (byteView f.mem) a v.blobs.size ∧
    f.rip = ctx.base + 672#64 ∧ PointArgs.sp f = PointArgs.sp s := by
  induction h with
  | @stop i time s eq guard =>
    subst i
    obtain ⟨pc,sp,ram,_⟩ := guard.state
    rw [if_neg (Nat.lt_irrefl _)] at pc
    refine ⟨?_,pc,sp⟩
    rw [tested,ram]
    exact before
  | more turn _ ih =>
    obtain ⟨ok,pc,sp⟩ := ih (turn.step before)
    exact ⟨ok,pc,sp.trans turn.stack.2⟩

#print axioms Turn.stack
#print axioms Turn.step
#print axioms guard_count
#print axioms exit_count
#print axioms Run.bound
#print axioms Run.complete
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
