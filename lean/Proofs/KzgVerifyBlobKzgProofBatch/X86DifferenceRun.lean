import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceCursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

inductive Trace where
  | stop (guard : Events)
  | more (guard : Events) (body : BodyTrace) (jump : Events) (tail : Trace)

def Trace.steps : Trace → Nat
  | .stop guard => guard.length
  | .more guard body jump tail => guard.length + body.steps + jump.length + tail.steps

def limit (ctx : Context) (n : Nat) := (bodyLimit ctx + 5) * n + 3

structure Turn (ctx : Context) (v : Input) (r : Region) (i : Nat)
    (s : Cpu) (body : BodyTrace) (u : Cpu) : Prop where
  lt : i < v.blobs.size
  guard : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s
  run : Body ctx v r i (tested s) body u
  exit : Exit ctx r v.blobs.size i u

inductive Run (ctx : Context) (v : Input) (r : Region) :
    Nat → Cpu → Trace → Cpu → Prop where
  | stop {i s} (atEnd : i = v.blobs.size) (guard : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) :
    Run ctx v r i s (.stop (guardLog s)) (tested s)
  | more {i s body u tail f} (turn : Turn ctx v r i s body u)
      (rest : Run ctx v r (i+1) (next u) tail f) :
    Run ctx v r i s (.more (guardLog s) body (jumpLog u) tail) f

variable {ctx : Context} {v : Input} {r : Region} {i : Nat}
    {s t u f : Cpu} {a : Batch} {body : BodyTrace} {trace : Trace}

theorem guarded (guard : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
    (before : Progress v r (byteView s.mem) a i) : Progress v r (byteView (tested s).mem) a i := by
  rw [tested,guard.state.2.2.1]
  exact before

theorem Turn.step (h : Turn ctx v r i s body u) (ready : Ready r v.capacity v.blobs.size)
    (before : Progress v r (byteView s.mem) a i) :
    Progress v r (byteView (next u).mem) a (i+1) ∧ PointArgs.sp u = PointArgs.sp s ∧
    PointArgs.sp (next u) = PointArgs.sp s ∧ body.steps ≤ bodyLimit ctx := by
  obtain ⟨_,stack,after,cost⟩ := h.run.result ready (guarded h.guard before) h.lt
  have sp := stack.trans h.guard.state.2.1
  obtain ⟨post,kept⟩ := h.exit.state h.lt
  exact ⟨after.keep ready (Differences.Frame.same kept),sp,post.trans sp,cost⟩

theorem guard_count (s : Cpu) : (guardLog s).length = 3 := rfl
theorem jump_count (s : Cpu) : (jumpLog s).length = 2 := rfl

theorem Run.result (h : Run ctx v r i s trace f) (ready : Ready r v.capacity v.blobs.size)
    (before : Progress v r (byteView s.mem) a i) :
    Progress v r (byteView f.mem) a v.blobs.size ∧
    f.rip = ctx.base + 1390#64 ∧ PointArgs.sp f = PointArgs.sp s ∧
    trace.steps ≤ limit ctx (v.blobs.size - i) := by
  induction h with
  | @stop i s eq guard =>
    subst i
    obtain ⟨pc,sp,_,_⟩ := guard.state
    rw [if_neg (Nat.lt_irrefl _)] at pc
    refine ⟨guarded guard before,pc,sp,?_⟩
    rw [Trace.steps,guard_count,Nat.sub_self,limit,Nat.mul_zero,Nat.zero_add]
  | @more i s body u tail f turn _ ih =>
    obtain ⟨post,_,stack,cost⟩ := turn.step ready before
    obtain ⟨done,pc,sp,bound⟩ := ih post
    refine ⟨done,pc,sp.trans stack,?_⟩
    have lt := turn.lt
    unfold limit at bound ⊢
    rw [Trace.steps,guard_count,jump_count,
      show v.blobs.size - i = v.blobs.size-(i+1)+1 by omega,Nat.mul_succ]
    omega

#print axioms guarded
#print axioms Turn.step
#print axioms guard_count
#print axioms jump_count
#print axioms Run.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
