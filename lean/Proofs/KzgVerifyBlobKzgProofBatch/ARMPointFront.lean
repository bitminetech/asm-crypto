import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSetupStart

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open PointSetup (left right output Kind)

def target (ctx : Context) (p : Kind) :=
  Dispatch.target ctx.profile (PointSetup.call p) ctx.base
def link (ctx : Context) (p : Kind) :=
  Dispatch.link 4 (PointSetup.call p) ctx.base
def entry (ctx : Context) (p : Kind) (s : State) :=
  PointSetup.launch p ctx.profile ctx.base s
def headLog (ctx : Context) (p : Kind) (s : State) :=
  PointSetup.log p ctx.profile ctx.base s

structure Front (ctx : Context) (r : Region) (n i : Nat) (p : Kind) (s : State) where
  start : PointSetup.Start p r n i ctx.profile ctx.base s
  cpu : State
  actual : cpu = entry ctx p s

variable {ctx : Context} {r : Region} {n i : Nat} {p : Kind} {s t : State} {row : Values}
    {v : Input} {a : Batch}

theorem Front.keeps (h : Front ctx r n i p s) (q : Address) (_hit : r.Contains q) :
    h.cpu.mem.cells q = s.mem.cells q := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2.1]

theorem Front.enter (h : Front ctx r n i p s) :
    Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (headLog ctx p s) h.cpu ∧
    h.cpu.pc = target ctx p ∧ h.cpu.readReg64 .lr = link ctx p ∧
    h.cpu.readReg64 .x0 = (left r n i p).base ∧
    h.cpu.readReg64 .x1 = (right r p).base ∧
    h.cpu.readReg64 .x2 = (output r n i p).base ∧
    h.cpu.sp = s.sp ∧ h.cpu.status = .Running := by
  rw [h.actual]
  obtain ⟨path,pos,ret,src,arg,dst,stack,_,live⟩ := h.start.enter
  exact ⟨path,pos,ret,src,arg,dst,stack,live⟩

theorem Front.stack (h : Front ctx r n i p s) :
    h.cpu.sp = s.sp :=
  h.enter.2.2.2.2.2.2.1

theorem Front.pair (h : Front ctx r n i p s) (g : Front ctx r n i p t)
    (same : s.sp = t.sp) :
    headLog ctx p s = headLog ctx p t ∧ h.cpu.sp = g.cpu.sp :=
  ⟨h.start.trace g.start same,by rw [h.stack,g.stack,same]⟩

theorem Front.current (h : Front ctx r v.blobs.size i p s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row) :
    Differences.Current v r h.cpu.mem a i row :=
  before.keep ready (Differences.Frame.same h.keeps)

theorem length (ctx : Context) (p : Kind) (s : State) : (headLog ctx p s).length ≤ 8 := by
  cases p
  · change 4 ≤ 8;decide
  · change 7 ≤ 8;decide
  · change 6 ≤ 8;decide

#print axioms Front.keeps
#print axioms Front.enter
#print axioms Front.stack
#print axioms Front.pair
#print axioms Front.current
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
