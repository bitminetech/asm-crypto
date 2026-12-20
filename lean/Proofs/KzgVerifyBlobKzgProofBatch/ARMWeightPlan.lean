import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightGrant

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Weights (Invariant)
variable {start : Nat}

structure AccessPlan (ctx : Context) (l : Caller.Layout) (v : Input) (p : Bool)
    (start : Nat) (t : State) : Prop where
  test : ∀ {i s}, Reached ctx v (l.scratch v) p start t i s → GuardAccess ctx p s
  setup : ∀ {i s}, Reached ctx v (l.scratch v) p start t i s → i < v.blobs.size →
    StartAccess ctx p (tested p s)
  mul : ∀ {i s}, Reached ctx v (l.scratch v) p start t i s → i < v.blobs.size →
    MulAccess (l.scratch v) (target ctx p) (entry ctx p (tested p s))
  jump : ∀ {i s}, Reached ctx v (l.scratch v) p start t i s → i < v.blobs.size →
    ExitAccess ctx p (Multiply.out (entry ctx p (tested p s)))

def AccessPlan.support (plan : AccessPlan ctx l v p start t)
    (first : Position ctx l v caller p start t)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v)
    (initial : Invariant p v (l.scratch v) t.mem a start) :
    Support ctx v (l.scratch v) p start t := by
  let test := fun {i s} (h : Reached ctx v (l.scratch v) p start t i s) =>
    (h.position first space held valid).guard space valid (plan.test h)
  let site := fun {i s} (h : Reached ctx v (l.scratch v) p start t i s) (lt : i < v.blobs.size) =>
    grant ((h.position first space held valid).start (test h) space held lt (plan.setup h lt))
      valid lt
      (testValues (test h) (h.values valid initial)) (plan.mul h lt)
  refine ⟨test,site,?_⟩
  intro i s h lt
  apply (h.position first space held valid).exit (test h) space held valid lt (site h lt)
  rw [(site h lt).cpu]
  exact plan.jump h lt

theorem Run.live (h : Run ctx v (l.scratch v) p i s trace f) :
    f.status = .Running := by
  induction h with
  | stop _ guard =>
    rw [tested,Loops.branch]
    exact guard.live
  | more _ _ ih => exact ih

#print axioms Run.live

#print axioms AccessPlan.support
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
