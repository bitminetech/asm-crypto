import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaStart

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open DeltaArgs (left right)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.RISCV64 (stackRegion)

def target (ctx : Context) (p : Bool) :=
  Dispatch.target ctx.profile (DeltaArgs.call p) ctx.base
def link (ctx : Context) (p : Bool) :=
  Dispatch.link 4 (DeltaArgs.call p) ctx.base
def entry (ctx : Context) (p : Bool) (s : CPU) :=
  DeltaArgs.launch p ctx.profile ctx.base s
def headLog (_ctx : Context) (p : Bool) (s : CPU) :=
  DeltaArgs.log p s

structure Front (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : CPU) where
  start : DeltaArgs.Start p r n i ctx.profile ctx.base s
  cpu : CPU
  actual : cpu = entry ctx p s

structure Negative (ctx : Context) (r : Region) (n i : Nat) (s : CPU)
    extends Front ctx r n i true s where
  access : NegSite (Negate.target ctx) cpu

structure Canon (ctx : Context) (r : Region) (n i : Nat) (s : CPU)
    extends Front ctx r n i false s where
  access : CanonSite (Canonical.target ctx) cpu
  extent : (stackRegion cpu).Valid
  far : (stackRegion cpu).Disjoint r
  room : 224 ≤ (cpu.reg 2#5).toNat

variable {ctx : Context} {r : Region} {n i : Nat} {p : Bool} {s t : CPU} {row : Values}
    {v : Input} {a : Batch}

theorem Front.keeps (h : Front ctx r n i p s) (q : Address) (_hit : r.Contains q) :
    h.cpu.mem.cells q = s.mem.cells q := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2]

theorem Front.enter (h : Front ctx r n i p s) :
    PointArgs.Path ctx.profile ctx.base s (headLog ctx p s) h.cpu ∧
    h.cpu.pc = target ctx p ∧ h.cpu.reg 1 = link ctx p ∧
    h.cpu.reg 10 = (left r n i p).base ∧
    h.cpu.reg 11 = (right r p).base ∧
    h.cpu.reg 2 = s.reg 2 := by
  rw [h.actual]
  obtain ⟨path,pos,ret,src,dst,stack,_⟩ := h.start.enter
  exact ⟨path,pos,ret,src,dst,stack⟩

theorem Front.pair (h : Front ctx r n i p s) (g : Front ctx r n i p t)
    (stack : s.reg 2 = t.reg 2) :
    headLog ctx p s = headLog ctx p t ∧ h.cpu.reg 2 = g.cpu.reg 2 := by
  refine ⟨h.start.trace g.start stack,?_⟩
  rw [h.enter.2.2.2.2.2,g.enter.2.2.2.2.2,stack]

theorem Front.current (h : Front ctx r v.blobs.size i p s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row) :
    Differences.Current v r h.cpu.mem a i row :=
  before.keep ready (Differences.Frame.same h.keeps)

theorem Negative.site (h : Negative ctx r n i s) :
    Negate.Site ctx r n i h.cpu := by
  obtain ⟨_,pos,ret,src,dst,_⟩ := h.enter
  exact ⟨pos,ret,src,dst,h.access⟩

theorem Canon.site (h : Canon ctx r n i s) :
    Canonical.Site ctx r h.cpu := by
  obtain ⟨_,pos,ret,src,dst,_⟩ := h.enter
  exact ⟨pos,ret,congrArg (fun b => (⟨b,32⟩ : Region)) src,congrArg (fun b => (⟨b,32⟩ : Region)) dst,
    h.access,h.extent,h.far,h.room⟩

#print axioms Front.keeps
#print axioms Front.enter
#print axioms Front.pair
#print axioms Front.current
#print axioms Negative.site
#print axioms Canon.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta
