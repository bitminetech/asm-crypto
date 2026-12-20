import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceCursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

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
    (s : CPU) (body : BodyTrace) (u : CPU) : Prop where
  lt : i < v.blobs.size
  guard : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size s
  run : Body ctx v r i (tested s) body u
  exit : Exit ctx r v.blobs.size i u

inductive Run (ctx : Context) (v : Input) (r : Region) :
    Nat → CPU → Trace → CPU → Prop where
  | stop {i s} (atEnd : i = v.blobs.size) (guard : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size s) :
    Run ctx v r i s (.stop (guardLog s)) (tested s)
  | more {i s body u tail f} (turn : Turn ctx v r i s body u)
      (rest : Run ctx v r (i+1) (next u) tail f) :
    Run ctx v r i s (.more (guardLog s) body (jumpLog u) tail) f

variable {ctx : Context} {v : Input} {r : Region} {i : Nat}
    {s t u f : CPU} {a : Batch} {body : BodyTrace} {trace : Trace}

theorem guarded (guard : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size s)
    (before : Progress v r s.mem a i) : Progress v r (tested s).mem a i := by
  rw [tested,guard.state.2.2.1]
  exact before

theorem Turn.step (h : Turn ctx v r i s body u) (ready : Ready r v.capacity v.blobs.size)
    (before : Progress v r s.mem a i) :
    Progress v r (next u).mem a (i+1) ∧ u.reg 2 = s.reg 2 ∧
    (next u).reg 2 = s.reg 2 ∧ body.steps ≤ bodyLimit ctx := by
  obtain ⟨_,stack,after,cost⟩ := h.run.result ready (guarded h.guard before) h.lt
  have sp := stack.trans h.guard.state.2.1
  obtain ⟨post,kept⟩ := h.exit.state h.lt
  exact ⟨after.keep ready (Differences.Frame.same kept),sp,post.trans sp,cost⟩

theorem guard_count (s : CPU) : (guardLog s).length = 1 := rfl
theorem jump_count (s : CPU) : (jumpLog s).length = 2 := rfl

theorem Run.result (h : Run ctx v r i s trace f) (ready : Ready r v.capacity v.blobs.size)
    (before : Progress v r s.mem a i) :
    Progress v r f.mem a v.blobs.size ∧
    f.pc = ctx.base + 972#64 ∧ f.reg 2 = s.reg 2 ∧
    trace.steps ≤ limit ctx (v.blobs.size - i) := by
  induction h with
  | @stop i s eq guard =>
    subst i
    obtain ⟨pc,sp,_,_⟩ := guard.state
    rw [if_neg (Nat.lt_irrefl _)] at pc
    refine ⟨guarded guard before,pc,sp,?_⟩
    rw [Trace.steps,guard_count,Nat.sub_self,limit,Nat.mul_zero,Nat.zero_add]
    decide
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage
