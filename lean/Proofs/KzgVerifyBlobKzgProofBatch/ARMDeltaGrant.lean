import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaFrame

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

structure Access (ctx : Context) (p : Bool) (s : State) : Prop extends Records.Installed ctx s where
  read : DeltaArgs.Granted p s

def Access.front (g : Access ctx p s)
    (d : Tail.Current l v caller s)
    (idx : p = true → s.readReg64 .x26 = BitVec.ofNat 64 i)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (DeltaArgs.offset p)) (live : s.status = .Running) :
    Front ctx (l.scratch v) v.blobs.size i p s := by
  refine ⟨⟨idx,fun _ => d.columns.ys,d.ptr,g.read,g.profile,pos,g.code,live⟩,
    entry ctx p s,rfl⟩

structure NegAccess (ctx : Context) (s : State) : Prop where
  start : Access ctx true s
  grant : NegSite (Negate.target ctx) (entry ctx true s)

structure CanonAccess (ctx : Context) (s : State) : Prop where
  start : Access ctx false s
  grant : CanonSite (Canonical.target ctx) (entry ctx false s)

def NegAccess.site (g : NegAccess ctx s)
    (d : Tail.Current l v caller s)
    (idx : s.readReg64 .x26 = BitVec.ofNat 64 i)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (DeltaArgs.offset true)) (live : s.status = .Running) :
    Negative ctx (l.scratch v) v.blobs.size i s := by
  let h := g.start.front d (fun _ => idx) pos live
  exact ⟨h,g.grant⟩

def CanonAccess.site (g : CanonAccess ctx s)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.pc = Negate.link ctx) (live : s.status = .Running) :
    Canon ctx (l.scratch v) v.blobs.size i s := by
  let h : Front ctx (l.scratch v) v.blobs.size i false s :=
    g.start.front d (by simp) pos live
  have fits : 128 ≤ (frame caller).depth := by change 128 ≤ 3856;decide
  have size : 128 ≤ 128 + (frame caller).link := by change 128 ≤ 128 + 0;decide
  have eq : stackRegion h.cpu = (⟨(frame caller).child - 128#64,128⟩ : Region) := by
    change (⟨h.cpu.sp - 128#64,128⟩ : Region) = _
    rw [h.stack d]
  refine ⟨h,g.grant,?_,?_⟩
  · rw [eq]
    exact Caller.wideValid space.room fits size
  · rw [eq]
    exact space.window fits size

#print axioms Access.front
#print axioms NegAccess.site
#print axioms CanonAccess.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
