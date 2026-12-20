import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSetupStart

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open PointSetup (left right output Kind)

def target (ctx : Context) (p : Kind) :=
  Dispatch.target ctx.profile (PointSetup.call p) ctx.base
def link (ctx : Context) (p : Kind) :=
  Dispatch.link 4 (PointSetup.call p) ctx.base
def entry (ctx : Context) (p : Kind) (s : CPU) :=
  PointSetup.launch p ctx.profile ctx.base s
def headLog (_ctx : Context) (p : Kind) (s : CPU) :=
  PointSetup.log p s

structure Front (ctx : Context) (r : Region) (n i : Nat) (p : Kind) (s : CPU) where
  start : PointSetup.Start p r n i ctx.profile ctx.base s
  cpu : CPU
  actual : cpu = entry ctx p s

variable {ctx : Context} {r : Region} {n i : Nat} {p : Kind} {s t : CPU} {row : Values}
    {v : Input} {a : Batch}

theorem Front.keeps (h : Front ctx r n i p s) (q : Address) (_hit : r.Contains q) :
    h.cpu.mem.cells q = s.mem.cells q := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2]

theorem Front.enter (h : Front ctx r n i p s) :
    PointArgs.Path ctx.profile ctx.base s (headLog ctx p s) h.cpu ∧
    h.cpu.pc = target ctx p ∧ h.cpu.reg 1 = link ctx p ∧
    h.cpu.reg 10 = (left r n i p).base ∧
    h.cpu.reg 11 = (right r p).base ∧
    h.cpu.reg 12 = (output r n i p).base ∧
    h.cpu.reg 2 = s.reg 2 := by
  rw [h.actual]
  obtain ⟨path,pos,ret,src,arg,dst,stack,_⟩ := h.start.enter
  exact ⟨path,pos,ret,src,arg,dst,stack⟩

theorem Front.stack (h : Front ctx r n i p s) :
    h.cpu.reg 2 = s.reg 2 :=
  h.enter.2.2.2.2.2.2

theorem Front.pair (h : Front ctx r n i p s) (g : Front ctx r n i p t)
    (same : s.reg 2 = t.reg 2) :
    headLog ctx p s = headLog ctx p t ∧ h.cpu.reg 2 = g.cpu.reg 2 :=
  ⟨h.start.trace g.start same,by rw [h.stack,g.stack,same]⟩

theorem Front.current (h : Front ctx r v.blobs.size i p s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row) :
    Differences.Current v r h.cpu.mem a i row :=
  before.keep ready (Differences.Frame.same h.keeps)

theorem length (ctx : Context) (p : Kind) (s : CPU) : (headLog ctx p s).length ≤ 8 := by
  cases p
  · change 4 ≤ 8;decide
  · change 7 ≤ 8;decide
  · change 8 ≤ 8;decide

#print axioms Front.keeps
#print axioms Front.enter
#print axioms Front.stack
#print axioms Front.pair
#print axioms Front.current
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
