import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightExit
import Proofs.KzgVerifyBlobKzgProofBatch.WeightBounds

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.X86_64 (leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open Weights (Bounds Invariant left right)

theorem Reached.values {start : Nat} (h : Reached ctx v (l.scratch v) p start t i s)
    (valid : (l.buffers v).Valid v) (initial : Invariant p v (l.scratch v) (Crypto.X86_64.byteView t.mem) a start) :
    Invariant p v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i := by
  induction h with
  | first => exact initial
  | step _ turn ih => exact turn.step valid.ready ih

theorem testValues (g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
    (d : Invariant p v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i) :
    Invariant p v (l.scratch v) (Crypto.X86_64.byteView (tested p s).mem) a i := by
  rw [tested,g.state.2.2.1]
  exact d

theorem actual (h : WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base ctx.adx ctx.auth s)
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (d : Invariant p v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i) :
    Bounds (l.scratch v) (leftRegion (entry ctx p s)) (rightRegion (entry ctx p s)) (resultRegion (entry ctx p s)) (Crypto.X86_64.byteView (entry ctx p s).mem) := by
  obtain ⟨_,_,_,a,b,c,_,ram,_⟩ := h.enter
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
  intro q hit
  rw [entry,ram,byteView_write64]
  exact BlsPairingCheck.outside_store _ _ h.safe q (fun bad => h.free q ⟨bad,hit⟩)

theorem childStack (h : WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base ctx.adx ctx.auth s) (d : Records.Current l v caller s) :
    (entry ctx p s).regs.get .rsp = (frame caller).child := by
  exact h.enter.2.2.2.2.2.2.1.trans (congrArg (· - 8#64) d.stack)

theorem stackSpace (space : Caller.Space l v (frame caller))
    (eq : t.regs.get .rsp = (frame caller).child) :
    (stackRegion t).Valid ∧ (stackRegion t).Disjoint (l.scratch v) ∧
    (scratchRegion t).Valid ∧ (scratchRegion t).Disjoint (l.scratch v) ∧
    (linkRegion t).Valid ∧ (linkRegion t).Disjoint (l.scratch v) := by
  have depth : 40 ≤ (frame caller).depth := by change 40 ≤ 3688;decide
  have len : 48 ≤ 40 + (frame caller).link := by change 48 ≤ 40 + 8;decide
  unfold stackRegion scratchRegion linkRegion Crypto.Kzg.FrMul.X86_64.savedBase
  rw [eq]
  have small := Nat.le_trans (show 40 ≤ 48 by decide) len
  exact ⟨Caller.wideValid space.room depth len,space.window depth len,
    Caller.wideValid space.room depth small,space.window depth small,space.link,space.linkScratch⟩

#print axioms childStack
#print axioms stackSpace

#print axioms Reached.values
#print axioms testValues
#print axioms actual
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
