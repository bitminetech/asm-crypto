import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightCursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Weights (Invariant)
open Crypto.Kzg.BatchImages.Workspace (Ready)

inductive Trace where
  | stop (guard : Events)
  | more (guard head : Events) (body : Multiply.Log) (jump : Events) (tail : Trace)

def Trace.steps : Trace → Nat
  | .stop guard => guard.length
  | .more guard head body jump tail =>
    guard.length + head.length + body.length + jump.length + tail.steps

def limit (n : Nat) := (Multiply.cost + 15) * n + 3

inductive Turn (ctx : Context) (v : Input) (r : Region) (p : Bool) (i : Nat)
    (s : Cpu) (body : Multiply.Log) : Cpu → Prop where
  | mk (lt : i < v.blobs.size) (guard : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
      (site : Site ctx r v.blobs.size i p (tested p s))
      (walk : Multiply.Run site.call body)
      (exit : Exit ctx r v.blobs.size i p (Multiply.out site.call.cpu)) :
    Turn ctx v r p i s body (Multiply.out site.call.cpu)

inductive Run (ctx : Context) (v : Input) (r : Region) (p : Bool) :
    Nat → Cpu → Trace → Cpu → Prop where
  | stop {i s} (atEnd : i = v.blobs.size) (guard : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) :
    Run ctx v r p i s (.stop (guardLog p s)) (tested p s)
  | more {i s body u tail f} (turn : Turn ctx v r p i s body u)
      (rest : Run ctx v r p (i+1) (next p u) tail f) :
    Run ctx v r p i s (.more (guardLog p s) (headLog ctx p (tested p s)) body (jumpLog p u) tail) f

variable {ctx : Context} {v : Input} {r : Region} {p : Bool} {i : Nat}
    {s t u f : Cpu} {a : Batch} {body : Multiply.Log} {trace : Trace}

theorem Turn.state (h : Turn ctx v r p i s body u) :
    i < v.blobs.size ∧ body.length = Multiply.cost ∧ Exit ctx r v.blobs.size i p u ∧
    PointArgs.sp u = PointArgs.sp s ∧ PointArgs.sp (next p u) = PointArgs.sp s := by
  cases h with
  | mk lt guard site walk exit =>
    have pre := site.enter.2.2.1.trans (congrArg (· - 8#64) guard.state.2.1)
    have done : PointArgs.sp (Multiply.out site.call.cpu) = PointArgs.sp s := by
      change PointArgs.sp site.call.cpu = PointArgs.sp s - 8#64 at pre
      have ret : PointArgs.sp (Multiply.out site.call.cpu) = PointArgs.sp site.call.cpu + 8#64 := walk.returned.stack
      rw [ret,pre];bv_omega
    exact ⟨lt,walk.length,exit,done,(exit.state lt).1.trans done⟩

theorem Turn.step (h : Turn ctx v r p i s body u) (ready : Ready r v.capacity v.blobs.size)
    (before : Invariant p v r (byteView s.mem) a i) :
    Invariant p v r (byteView (next p u).mem) a (i+1) := by
  cases h with
  | mk lt guard site walk exit =>
    have pre : Invariant p v r (byteView (tested p s).mem) a i := by
      rw [tested,guard.state.2.2.1];exact before
    have updated := pre.step ready lt site.start.positive (fun _ _ args => site.write ready lt args)
    exact updated.keep ready (exit.state lt).2

theorem guard_count (p : Bool) (s : Cpu) :
    (guardLog p s).length = 3 := by cases p <;> rfl

theorem head_count (ctx : Context) (p : Bool) (s : Cpu) :
    (headLog ctx p s).length = (if p then 8 else 6) := by cases p <;> rfl

theorem jump_count (p : Bool) (s : Cpu) :
    (jumpLog p s).length = 2 := by cases p <;> rfl

theorem Run.bound (h : Run ctx v r p i s trace f) : trace.steps ≤ limit (v.blobs.size - i) := by
  induction h with
  | stop eq _ =>
    rw [Trace.steps,guard_count,eq,Nat.sub_self,limit,Nat.mul_zero,Nat.zero_add]
  | @more i s body u tail f turn _ ih =>
    obtain ⟨lt,len,_⟩ := turn.state
    unfold limit at ih ⊢
    rw [Trace.steps,guard_count,head_count,len,jump_count,
      show v.blobs.size - i = v.blobs.size-(i+1)+1 by omega,Nat.mul_succ]
    cases p <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem Run.complete (h : Run ctx v r p i s trace f) (ready : Ready r v.capacity v.blobs.size)
    (before : Invariant p v r (byteView s.mem) a i) :
    Invariant p v r (byteView f.mem) a v.blobs.size ∧
    f.rip = ctx.base + BitVec.ofNat 64 (x86Site (loop p)).stop ∧ PointArgs.sp f = PointArgs.sp s := by
  induction h with
  | @stop i s eq guard =>
    subst i
    obtain ⟨pc,sp,ram,_⟩ := guard.state
    rw [if_neg (Nat.lt_irrefl _)] at pc
    refine ⟨?_,pc,sp⟩
    rw [tested,ram]
    exact before
  | more turn _ ih =>
    obtain ⟨ok,pc,sp⟩ := ih (turn.step ready before)
    exact ⟨ok,pc,sp.trans turn.state.2.2.2.2⟩

#print axioms Turn.state
#print axioms Turn.step
#print axioms guard_count
#print axioms head_count
#print axioms jump_count
#print axioms Run.bound
#print axioms Run.complete
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
