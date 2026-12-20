import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaGrant

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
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

open Tail (Held Passed)
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.X86_64 (wideStack outputRegion)
open Crypto.Kzg.G1Fft.X86_64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

open DifferenceStage (tested)

structure Plan (ctx : Context) (s : Cpu) : Prop where
  neg : NegAccess ctx s
  canon : CanonAccess ctx (Negate.out (entry ctx true s))

def Plan.setup (g : Plan ctx s) (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (before : Differences.Current v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i row)
    (idx : s.regs.get .rax = BitVec.ofNat 64 i)
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (DeltaArgs.offset true)) (live : s.ms = none) :
    Setup ctx (l.scratch v) v.blobs.size i s := by
  let h := g.neg.site d space idx pos live
  have m := h.passed d valid space held before
  have cur := d.advance m.1.toStep space
  have next := (h.result valid.ready before).1
  exact ⟨h,_,rfl,g.canon.site cur space next m.2⟩

theorem testFrame (g : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) :
    Passed ctx l v caller s (tested s) := by
  have eq : Loops.index (DifferenceStage.tested s) = Loops.index s := g.state.2.2.2.2
  refine ⟨⟨⟨?_,g.state.2.1,?_⟩⟩,eq⟩
  · rw [tested,Loops.branch _ _ g.live g.canonicalPC]
    constructor <;> rfl
  · rw [tested,g.state.2.2.1]
    exact Caller.Progress.refl _ _ _ _ _ _ _

def Plan.begin (g : Plan ctx (tested s))
    (d : Tail.Position ctx l v caller i s) (test : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (lt : i < v.blobs.size) (before : Differences.Current v (l.scratch v) (Crypto.X86_64.byteView (tested s).mem) a i row) :
    Setup ctx (l.scratch v) v.blobs.size i (tested s) := by
  have m : Passed ctx l v caller s (tested s) := testFrame test
  have cur := d.toCurrent.advance m.toStep space
  have pos := test.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  have idx : Loops.index s = BitVec.ofNat 64 i := by rw [← d.index];simp
  refine g.setup cur valid space held before ?_ pos ?_
  · rw [tested,Loops.branch _ _ test.live test.canonicalPC]
    exact idx
  · rw [tested,Loops.branch _ _ test.live test.canonicalPC]
    exact test.live

#print axioms Plan.setup
#print axioms testFrame
#print axioms Plan.begin
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
