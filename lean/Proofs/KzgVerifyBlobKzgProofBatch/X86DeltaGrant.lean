import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaFrame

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

structure Access (ctx : Context) (p : Bool) (s : Cpu) : Prop extends Records.Installed ctx s where
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s (DeltaArgs.ops p)
  can : canonical (target ctx p) = true
  push : Crypto.HMACSHA256.X86_64.PermittedAccesses ctx.auth
    (Crypto.ChaCha20.X86_64.execute (DeltaArgs.ops p) s)
    (Calls.call ctx.profile (DeltaArgs.call p)) (Calls.callPush s)

def Access.front (g : Access ctx p s)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (idx : p = true → s.regs.get .rax = BitVec.ofNat 64 i)
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (DeltaArgs.offset p)) (live : s.ms = none) :
    Front ctx (l.scratch v) v.blobs.size i p s := by
  refine ⟨⟨idx,fun _ => d.columns.ys,d.scratch,g.profile,pos,g.code,g.entry,live,g.ready,g.can,g.push,?_,?_⟩,
    entry ctx p s,rfl⟩
  · rw [PointArgs.sp,d.stack]
    exact space.link
  · rw [PointArgs.sp,d.stack]
    exact space.linkScratch

structure NegAccess (ctx : Context) (s : Cpu) : Prop where
  start : Access ctx true s
  grant : NegSite (Negate.target ctx) ctx.auth (entry ctx true s)

structure CanonAccess (ctx : Context) (s : Cpu) : Prop where
  start : Access ctx false s
  grant : CanonSite (Canonical.target ctx) ctx.auth (entry ctx false s)

def NegAccess.site (g : NegAccess ctx s)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (idx : s.regs.get .rax = BitVec.ofNat 64 i)
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (DeltaArgs.offset true)) (live : s.ms = none) :
    Negative ctx (l.scratch v) v.blobs.size i s := by
  let h := g.start.front d space (fun _ => idx) pos live
  refine ⟨h,g.grant,?_,?_⟩
  · change (⟨h.cpu.regs.get .rsp,8⟩ : Region).Valid
    rw [h.stack d]
    exact space.link
  · change (l.scratch v).Disjoint ⟨h.cpu.regs.get .rsp,8⟩
    rw [h.stack d]
    exact fun q hit => space.linkScratch q hit.symm

def CanonAccess.site (g : CanonAccess ctx s)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.rip = Negate.link ctx) (live : s.ms = none) :
    Canon ctx (l.scratch v) v.blobs.size i s := by
  let h : Front ctx (l.scratch v) v.blobs.size i false s :=
    g.start.front d space (by simp) pos live
  have fits : 136 ≤ (frame caller).depth := by change 136 ≤ 3688;decide
  have size : 144 ≤ 136 + (frame caller).link := by change 144 ≤ 136 + 8;decide
  have eq : wideStack h.cpu = (⟨(frame caller).child - 136#64,144⟩ : Region) := by
    change (⟨h.cpu.regs.get .rsp - 136#64,144⟩ : Region) = _
    rw [h.stack d]
  refine ⟨h,g.grant,?_,?_⟩
  · rw [eq]
    exact Caller.wideValid space.room fits size
  · rw [eq]
    exact space.window fits size

#print axioms Access.front
#print axioms NegAccess.site
#print axioms CanonAccess.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
