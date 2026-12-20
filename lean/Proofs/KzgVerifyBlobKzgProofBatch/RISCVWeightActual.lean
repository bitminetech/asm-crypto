import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightExit
import Proofs.KzgVerifyBlobKzgProofBatch.WeightBounds

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.RISCV64 (leftRegion rightRegion resultRegion stackRegion)
open Weights (Bounds Invariant left right)

theorem Reached.values {start : Nat} (h : Reached ctx v (l.scratch v) p start t i s)
    (valid : (l.buffers v).Valid v) (initial : Invariant p v (l.scratch v) t.mem a start) :
    Invariant p v (l.scratch v) s.mem a i := by
  induction h with
  | first => exact initial
  | step _ turn ih => exact turn.step valid.ready ih

theorem testValues (g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s)
    (d : Invariant p v (l.scratch v) s.mem a i) :
    Invariant p v (l.scratch v) (tested p s).mem a i := by
  rw [tested,g.state.2.2.1]
  exact d

theorem actual (h : WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base s)
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (d : Invariant p v (l.scratch v) s.mem a i) :
    Bounds (l.scratch v) (leftRegion (entry ctx p s)) (rightRegion (entry ctx p s)) (resultRegion (entry ctx p s)) (entry ctx p s).mem := by
  obtain ⟨_,_,_,a,b,c,_,ram⟩ := h.enter
  have one : leftRegion (entry ctx p s) = left (l.scratch v) v.blobs.size i p := by
    have eq := congrArg (fun q => (⟨q,32⟩ : Region)) a
    cases p <;> exact eq
  have two : rightRegion (entry ctx p s) = right (l.scratch v) v.blobs.size i p := by
    have eq := congrArg (fun q => (⟨q,32⟩ : Region)) b
    cases p <;> exact eq
  have three : resultRegion (entry ctx p s) = cell (l.scratch v) v.blobs.size i p :=
    congrArg (fun q => (⟨q,32⟩ : Region)) c
  rw [one,two,three]
  apply d.bounds valid.ready lt h.positive
  intro q _
  rw [entry,ram]

theorem childStack (h : WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base s) (d : Records.Current l v caller s) :
    (entry ctx p s).reg 2 = (frame caller).child := by
  rw [entry,h.enter.2.2.2.2.2.2.1,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem stackSpace (space : Caller.Space l v (frame caller))
    (eq : t.reg 2 = (frame caller).child) :
    (stackRegion t).Valid ∧ (stackRegion t).Disjoint (l.scratch v) := by
  have depth : 80 ≤ (frame caller).depth := by change 80 ≤ 3904;decide
  have len : 80 ≤ 80 + (frame caller).link := by change 80 ≤ 80 + 0;decide
  unfold stackRegion Crypto.Kzg.FrMul.RISCV64.savedStack
  rw [eq]
  exact ⟨Caller.wideValid space.room depth len,space.window depth len⟩

#print axioms childStack
#print axioms stackSpace

#print axioms Reached.values
#print axioms testValues
#print axioms actual
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
