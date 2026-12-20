import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta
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
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.RISCV64 (stackRegion outputRegion)
open Crypto.Kzg.G1Fft.RISCV64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

structure Access (ctx : Context) (p : Bool) (s : CPU) : Prop extends Records.Installed ctx s where
  read : Crypto.AES128CTR.RISCV64.DataGrants ((DeltaArgs.ops p).map Crypto.AES128CTR.RISCV64.Op.core) s

def Access.front (g : Access ctx p s)
    (d : Tail.Current l v caller s)
    (idx : p = true → s.reg 24 = BitVec.ofNat 64 i)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (DeltaArgs.offset p)) :
    Front ctx (l.scratch v) v.blobs.size i p s := by
  refine ⟨⟨idx,fun _ => d.columns.ys,d.ptr,g.profile,pos,g.code,g.entry,g.read⟩,
    entry ctx p s,rfl⟩

structure NegAccess (ctx : Context) (s : CPU) : Prop where
  start : Access ctx true s
  grant : NegSite (Negate.target ctx) (entry ctx true s)

structure CanonAccess (ctx : Context) (s : CPU) : Prop where
  start : Access ctx false s
  grant : CanonSite (Canonical.target ctx) (entry ctx false s)

def NegAccess.site (g : NegAccess ctx s)
    (d : Tail.Current l v caller s)
    (idx : s.reg 24 = BitVec.ofNat 64 i)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (DeltaArgs.offset true)) :
    Negative ctx (l.scratch v) v.blobs.size i s := by
  let h := g.start.front d (fun _ => idx) pos
  exact ⟨h,g.grant⟩

def CanonAccess.site (g : CanonAccess ctx s)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.pc = Negate.link ctx) :
    Canon ctx (l.scratch v) v.blobs.size i s := by
  let h : Front ctx (l.scratch v) v.blobs.size i false s :=
    g.start.front d (by simp) pos
  have fits : 224 ≤ (frame caller).depth := by change 224 ≤ 3904;decide
  have size : 224 ≤ 224 + (frame caller).link := by change 224 ≤ 224 + 0;decide
  have eq : stackRegion h.cpu = (⟨(frame caller).child - 224#64,224⟩ : Region) := by
    change (⟨h.cpu.reg 2 - 224#64,224⟩ : Region) = _
    rw [h.stack d]
  refine ⟨h,g.grant,?_,?_,?_⟩
  · rw [eq]
    exact Caller.wideValid space.room fits size
  · rw [eq]
    exact space.window fits size
  · change 224 ≤ (h.cpu.reg 2).toNat
    rw [h.stack d]
    exact fits.trans (Crypto.BlsMillerLoop.Stack.available space.room)

#print axioms Access.front
#print axioms NegAccess.site
#print axioms CanonAccess.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta
