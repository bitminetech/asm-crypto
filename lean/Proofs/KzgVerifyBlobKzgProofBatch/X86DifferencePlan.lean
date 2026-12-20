import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceCycle

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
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
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Passed Step)
open Differences (Progress)
variable {row : Values} {m : Cpu} {tr : BodyTrace} {trace : Trace}

structure AccessPlan (ctx : Context) (l : Caller.Layout) (v : Input) (t : Cpu) : Prop where
  test : ∀ {i s}, Reached ctx v (l.scratch v) t i s → GuardAccess ctx s
  call : ∀ {i s}, Reached ctx v (l.scratch v) t i s → i < v.blobs.size → BodyAccess ctx l v i (tested s)
  back : ∀ {i s tr u}, Reached ctx v (l.scratch v) t i s → i < v.blobs.size → Body ctx v (l.scratch v) i (tested s) tr u → ExitAccess ctx u

noncomputable def AccessPlan.support (plan : AccessPlan ctx l v t)
    (first : Tail.Position ctx l v caller 0 t)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (initial : Weights.Weighted v (l.scratch v) (Crypto.X86_64.byteView t.mem) a) :
    Support ctx v (l.scratch v) t := by
  let test := fun {i s} (h : Reached ctx v (l.scratch v) t i s) =>
    guard (h.state first space held valid initial).1 space valid (plan.test h)
  refine ⟨test,?_,?_⟩
  · intro i s h lt
    have now := h.state first space held valid initial
    have row := (guarded (test h) now.2).current lt
    exact (plan.call h lt).begin now.1 (test h) space held valid lt (Classical.choose_spec row)
  · intro i s tr u h lt run
    have now := h.state first space held valid initial
    exact returning now.1 (test h) space held valid lt now.2 run (plan.back h lt run)

#print axioms AccessPlan.support
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
