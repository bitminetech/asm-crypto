import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightCursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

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
    (s : CPU) (body : Multiply.Log) : CPU → Prop where
  | mk (lt : i < v.blobs.size) (guard : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s)
      (site : Site ctx r v.blobs.size i p (tested p s))
      (walk : Multiply.Run site.call body)
      (exit : Exit ctx r v.blobs.size i p (Multiply.out site.call.cpu)) :
    Turn ctx v r p i s body (Multiply.out site.call.cpu)

inductive Run (ctx : Context) (v : Input) (r : Region) (p : Bool) :
    Nat → CPU → Trace → CPU → Prop where
  | stop {i s} (atEnd : i = v.blobs.size) (guard : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s) :
    Run ctx v r p i s (.stop (guardLog p s)) (tested p s)
  | more {i s body u tail f} (turn : Turn ctx v r p i s body u)
      (rest : Run ctx v r p (i+1) (next p u) tail f) :
    Run ctx v r p i s (.more (guardLog p s) (headLog ctx p (tested p s)) body (jumpLog p u) tail) f

variable {ctx : Context} {v : Input} {r : Region} {p : Bool} {i : Nat}
    {s t u f : CPU} {a : Batch} {body : Multiply.Log} {trace : Trace}

theorem Turn.state (h : Turn ctx v r p i s body u) :
    i < v.blobs.size ∧ body.length = Multiply.cost ∧ Exit ctx r v.blobs.size i p u ∧
    u.reg 2 = s.reg 2 ∧ (next p u).reg 2 = s.reg 2 := by
  cases h with
  | mk lt guard site walk exit =>
    have pre := site.enter.2.2.1.trans guard.state.2.1
    have done : (Multiply.out site.call.cpu).reg 2 = s.reg 2 := by
      exact walk.returned.stack.trans pre
    exact ⟨lt,walk.length,exit,done,(exit.state lt).1.trans done⟩

theorem Turn.step (h : Turn ctx v r p i s body u) (ready : Ready r v.capacity v.blobs.size)
    (before : Invariant p v r s.mem a i) :
    Invariant p v r (next p u).mem a (i+1) := by
  cases h with
  | mk lt guard site walk exit =>
    have pre : Invariant p v r (tested p s).mem a i := by
      rw [tested,guard.state.2.2.1];exact before
    have updated := pre.step ready lt site.start.positive (fun _ _ args => site.write ready lt args)
    exact updated.keep ready (exit.state lt).2

theorem guard_count (p : Bool) (s : CPU) :
    (guardLog p s).length = (if p then 1 else 2) := by cases p <;> rfl

theorem head_count (ctx : Context) (p : Bool) (s : CPU) :
    (headLog ctx p s).length = (if p then 7 else 6) := by cases p <;> rfl

theorem jump_count (p : Bool) (s : CPU) :
    (jumpLog p s).length = (if p then 2 else 4) := by cases p <;> rfl

theorem Run.bound (h : Run ctx v r p i s trace f) : trace.steps ≤ limit (v.blobs.size - i) := by
  induction h with
  | stop eq _ =>
    rw [Trace.steps,guard_count,eq,Nat.sub_self,limit,Nat.mul_zero,Nat.zero_add]
    cases p <;> decide
  | @more i s body u tail f turn _ ih =>
    obtain ⟨lt,len,_⟩ := turn.state
    unfold limit at ih ⊢
    rw [Trace.steps,guard_count,head_count,len,jump_count,
      show v.blobs.size - i = v.blobs.size-(i+1)+1 by omega,Nat.mul_succ]
    cases p <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem Run.complete (h : Run ctx v r p i s trace f) (ready : Ready r v.capacity v.blobs.size)
    (before : Invariant p v r s.mem a i) :
    Invariant p v r f.mem a v.blobs.size ∧
    f.pc = ctx.base + BitVec.ofNat 64 (rvSite (loop p)).stop ∧ f.reg 2 = s.reg 2 := by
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
