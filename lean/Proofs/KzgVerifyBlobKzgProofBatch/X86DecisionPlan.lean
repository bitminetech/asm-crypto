import Proofs.KzgVerifyBlobKzgProofBatch.X86PairPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Decision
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

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

structure AccessPlan (ctx : Context) (rom : Rom) (l : Caller.Layout) (v : Input)
    (a : Batch) (s : Cpu) where
  sums : Accumulation.AccessPlan ctx rom l v a s
  build : ∀ {h t}, Accumulation.Run ctx rom v (l.scratch v) a s h t →
    PacketBuild.AccessPlan ctx l v t
  check : ∀ {h t k z}, Accumulation.Run ctx rom v (l.scratch v) a s h t →
    PacketBuild.Run ctx v (l.scratch v) l.settings l.valid t k z → Pairing.AccessPlan ctx l v z

noncomputable def AccessPlan.support (plan : AccessPlan ctx rom l v a s)
    (data : Caller.Contents l v (Crypto.X86_64.byteView s.mem))
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (pc : s.rip = ctx.base + 704#64) (live : s.ms = none)
    (random : Transcript.Randomized v (l.scratch v) (Crypto.X86_64.byteView s.mem) a) :
    Support ctx rom v (l.scratch v) l.settings l.valid a s := by
  refine ⟨plan.sums.support d valid space held pc live random,?_,?_⟩
  · intro h t run
    obtain ⟨cur,step,alive⟩ := run.frameState d valid space held
    exact (plan.build run).setup cur valid space (step.inputs space held data)
      (run.result valid.ready).2.1 alive
  · intro h t k z run build
    have base := (run.frameState d valid space held).1
    obtain ⟨now,_,next,alive⟩ := build.frameState base valid space
    exact (plan.check run build).setup now space next alive

theorem Run.published {tr : Trace} (run : Run ctx rom v (l.scratch v) l.settings l.valid a s tr z)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Caller.Published ctx.parent l v (frame caller) 48 (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView z.mem) ∧ z.ms = none := by
  cases run with
  | mk sums build check =>
    obtain ⟨cur,step,_⟩ := sums.frameState d valid space held
    obtain ⟨now,mid,_⟩ := build.frameState cur valid space
    have packet := (build.result valid.ready (sums.result valid.ready).1).2.2.1
    obtain ⟨last,live⟩ := check.published now valid space packet
    have done := (mid.unpublished space (Initialize.split space.room)).publish last
    exact ⟨step.publish done,live⟩

#print axioms AccessPlan.support
#print axioms Run.published
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Decision
