import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaStart

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open DeltaArgs (left right)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.X86_64 (wideStack)

def target (ctx : Context) (p : Bool) :=
  Dispatch.target ctx.profile (DeltaArgs.call p) ctx.base
def link (ctx : Context) (p : Bool) :=
  Dispatch.link 5 (DeltaArgs.call p) ctx.base
def entry (ctx : Context) (p : Bool) (s : Cpu) :=
  DeltaArgs.launch p ctx.profile ctx.base s
def headLog (ctx : Context) (p : Bool) (s : Cpu) :=
  DeltaArgs.fullLog p ctx.profile s

structure Front (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu) where
  start : DeltaArgs.Start p r n i ctx.profile ctx.base ctx.adx ctx.auth s
  cpu : Cpu
  actual : cpu = entry ctx p s

structure Negative (ctx : Context) (r : Region) (n i : Nat) (s : Cpu)
    extends Front ctx r n i true s where
  access : NegSite (Negate.target ctx) ctx.auth cpu
  extent : (Crypto.KzgFrNeg.X86_64.stackRegion cpu).Valid
  far : r.Disjoint (Crypto.KzgFrNeg.X86_64.stackRegion cpu)

structure Canon (ctx : Context) (r : Region) (n i : Nat) (s : Cpu)
    extends Front ctx r n i false s where
  access : CanonSite (Canonical.target ctx) ctx.auth cpu
  extent : (wideStack cpu).Valid
  far : (wideStack cpu).Disjoint r

variable {ctx : Context} {r : Region} {n i : Nat} {p : Bool} {s t : Cpu} {row : Values}
    {v : Input} {a : Batch}

theorem Front.keeps (h : Front ctx r n i p s) (q : Address) (hit : r.Contains q) :
    (byteView h.cpu.mem).cells q = (byteView s.mem).cells q := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.1,Crypto.X86_64.byteView_write64]
  exact BlsPairingCheck.outside_store _ _ h.start.safe q (fun bad => h.start.free q ⟨bad,hit⟩)

theorem Front.enter (h : Front ctx r n i p s) :
    Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (headLog ctx p s) h.cpu ∧
    h.cpu.rip = target ctx p ∧ h.cpu.mem.readSize .q (PointArgs.sp h.cpu) = link ctx p ∧
    h.cpu.regs.get .rdi = (left r n i p).base ∧
    h.cpu.regs.get .rsi = (right r p).base ∧
    PointArgs.sp h.cpu = PointArgs.sp s - 8#64 ∧ h.cpu.ms = none := by
  rw [h.actual]
  obtain ⟨path,pos,ret,src,dst,stack,_,live⟩ := h.start.enter
  exact ⟨path,pos,ret,src,dst,stack,live⟩

theorem Front.pair (h : Front ctx r n i p s) (g : Front ctx r n i p t)
    (stack : PointArgs.sp s = PointArgs.sp t) :
    headLog ctx p s = headLog ctx p t ∧ PointArgs.sp h.cpu = PointArgs.sp g.cpu := by
  refine ⟨h.start.trace g.start stack,?_⟩
  rw [h.enter.2.2.2.2.2.1,g.enter.2.2.2.2.2.1,stack]

theorem Front.current (h : Front ctx r v.blobs.size i p s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row) :
    Differences.Current v r (byteView h.cpu.mem) a i row :=
  before.keep ready (Differences.Frame.same h.keeps)

theorem Negative.site (h : Negative ctx r n i s) :
    Negate.Site ctx r n i h.cpu := by
  obtain ⟨_,pos,ret,src,dst,_,live⟩ := h.enter
  exact ⟨pos,ret,src,dst,h.access,live,h.extent,h.far⟩

theorem Canon.site (h : Canon ctx r n i s) :
    Canonical.Site ctx r h.cpu := by
  obtain ⟨_,pos,ret,src,dst,_,live⟩ := h.enter
  exact ⟨pos,ret,congrArg (fun b => (⟨b,32⟩ : Region)) src,congrArg (fun b => (⟨b,32⟩ : Region)) dst,
    h.access,h.extent,h.far,live⟩

#print axioms Front.keeps
#print axioms Front.enter
#print axioms Front.pair
#print axioms Front.current
#print axioms Negative.site
#print axioms Canon.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
