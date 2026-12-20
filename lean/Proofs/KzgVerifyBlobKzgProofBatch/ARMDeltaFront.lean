import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaStart

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open DeltaArgs (left right)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.ARM64 (stackRegion)

def target (ctx : Context) (p : Bool) :=
  Dispatch.target ctx.profile (DeltaArgs.call p) ctx.base
def link (ctx : Context) (p : Bool) :=
  Dispatch.link 4 (DeltaArgs.call p) ctx.base
def entry (ctx : Context) (p : Bool) (s : State) :=
  DeltaArgs.launch p ctx.profile ctx.base s
def headLog (ctx : Context) (p : Bool) (s : State) :=
  DeltaArgs.log p ctx.profile ctx.base s

structure Front (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : State) where
  start : DeltaArgs.Start p r n i ctx.profile ctx.base s
  cpu : State
  actual : cpu = entry ctx p s

structure Negative (ctx : Context) (r : Region) (n i : Nat) (s : State)
    extends Front ctx r n i true s where
  access : NegSite (Negate.target ctx) cpu

structure Canon (ctx : Context) (r : Region) (n i : Nat) (s : State)
    extends Front ctx r n i false s where
  access : CanonSite (Canonical.target ctx) cpu
  extent : (stackRegion cpu).Valid
  far : (stackRegion cpu).Disjoint r

variable {ctx : Context} {r : Region} {n i : Nat} {p : Bool} {s t : State} {row : Values}
    {v : Input} {a : Batch}

theorem Front.keeps (h : Front ctx r n i p s) (q : Address) (_hit : r.Contains q) :
    h.cpu.mem.cells q = s.mem.cells q := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.1]

theorem Front.enter (h : Front ctx r n i p s) :
    Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (headLog ctx p s) h.cpu ∧
    h.cpu.pc = target ctx p ∧ h.cpu.readReg64 .lr = link ctx p ∧
    h.cpu.readReg64 .x0 = (left r n i p).base ∧
    h.cpu.readReg64 .x1 = (right r p).base ∧
    h.cpu.sp = s.sp ∧ h.cpu.status = .Running := by
  rw [h.actual]
  obtain ⟨path,pos,ret,src,dst,stack,_,live⟩ := h.start.enter
  exact ⟨path,pos,ret,src,dst,stack,live⟩

theorem Front.pair (h : Front ctx r n i p s) (g : Front ctx r n i p t)
    (stack : s.sp = t.sp) :
    headLog ctx p s = headLog ctx p t ∧ h.cpu.sp = g.cpu.sp := by
  refine ⟨h.start.trace g.start stack,?_⟩
  rw [h.enter.2.2.2.2.2.1,g.enter.2.2.2.2.2.1,stack]

theorem Front.current (h : Front ctx r v.blobs.size i p s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row) :
    Differences.Current v r h.cpu.mem a i row :=
  before.keep ready (Differences.Frame.same h.keeps)

theorem Negative.site (h : Negative ctx r n i s) :
    Negate.Site ctx r n i h.cpu := by
  obtain ⟨_,pos,ret,src,dst,_,live⟩ := h.enter
  exact ⟨pos,ret,src,dst,h.access,live⟩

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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
