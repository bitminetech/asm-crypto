import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaGrant

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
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
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.ARM64 (stackRegion outputRegion)
open Crypto.Kzg.G1Fft.ARM64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

open DifferenceStage (tested)

structure Plan (ctx : Context) (s : State) : Prop where
  neg : NegAccess ctx s
  canon : CanonAccess ctx (Negate.out (entry ctx true s))

def Plan.setup (g : Plan ctx s) (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (before : Differences.Current v (l.scratch v) s.mem a i row)
    (idx : s.readReg64 .x26 = BitVec.ofNat 64 i)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (DeltaArgs.offset true)) (live : s.status = .Running) :
    Setup ctx (l.scratch v) v.blobs.size i s := by
  let h := g.neg.site d idx pos live
  have m := h.passed valid space held before
  have cur := d.advance m.1.toStep space
  have next := (h.result valid.ready before).1
  exact ⟨h,_,rfl,g.canon.site cur space next m.2⟩

theorem testFrame (g : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size s) :
    Passed ctx l v caller s (tested s) := by
  have eq : (DifferenceStage.tested s).readReg64 .x26 = s.readReg64 .x26 := g.state.2.2.2.2
  refine ⟨⟨⟨?_,g.state.2.1,?_⟩,?_⟩,eq⟩
  · rw [tested,Loops.branch]
    constructor <;> rfl
  · rw [tested,g.state.2.2.1]
    exact Caller.Progress.refl _ _ _ _ _ _ _
  · rw [tested,Loops.branch];rfl

def Plan.begin (g : Plan ctx (tested s))
    (d : Tail.Position ctx l v caller i s) (test : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (lt : i < v.blobs.size) (before : Differences.Current v (l.scratch v) (tested s).mem a i row) :
    Setup ctx (l.scratch v) v.blobs.size i (tested s) := by
  have m : Passed ctx l v caller s (tested s) := testFrame test
  have cur := d.toCurrent.advance m.toStep space
  have pos := test.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  have idx : s.readReg64 .x26 = BitVec.ofNat 64 i := by rw [← d.index];simp
  refine g.setup cur valid space held before ?_ pos ?_
  · rw [tested,Loops.branch]
    exact idx
  · rw [tested,Loops.branch]
    exact test.live

#print axioms Plan.setup
#print axioms testFrame
#print axioms Plan.begin
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
