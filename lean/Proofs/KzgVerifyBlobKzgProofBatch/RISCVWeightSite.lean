import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightMul
import Proofs.KzgVerifyBlobKzgProofBatch.WeightOperands
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)
open Weights (cell left right Arguments Write)
open Records (Context Events)

def target (ctx : Context) (p : Bool) :=
  Dispatch.target ctx.profile (WeightArgs.call p) ctx.base
def link (ctx : Context) (p : Bool) :=
  Dispatch.link 4 (WeightArgs.call p) ctx.base
def entry (ctx : Context) (p : Bool) (s : CPU) :=
  WeightArgs.launch p ctx.profile ctx.base s
def headLog (_ctx : Context) (p : Bool) (s : CPU) :=
  WeightArgs.log p s

structure Setup (dest : Address) (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : CPU) where
  start : WeightArgs.Start p r n i ctx.profile ctx.base s
  call : Invocation dest
  cpu : call.cpu = entry ctx p s
  away : (stackRegion call.cpu).Disjoint r

abbrev Site (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : CPU) :=
  Setup (target ctx p) ctx r n i p s

variable {ctx : Context} {r : Region} {n i cap : Nat} {p : Bool} {s t : CPU}
    {x y : Fr} {log : Multiply.Log}

theorem Site.keeps (h : Site ctx r n i p s) (q : Address) (_hit : r.Contains q) :
    h.call.cpu.mem.cells q = s.mem.cells q := by
  rw [h.cpu,entry,h.start.enter.2.2.2.2.2.2.2]

theorem Site.enter (h : Site ctx r n i p s) :
    PointArgs.Path ctx.profile ctx.base s (headLog ctx p s) h.call.cpu ∧
    h.call.cpu.reg 1 = link ctx p ∧ h.call.cpu.reg 2 = s.reg 2 ∧
    leftRegion h.call.cpu = left r n i p ∧ rightRegion h.call.cpu = right r n i p ∧
    resultRegion h.call.cpu = cell r n i p := by
  obtain ⟨path,_,ret,a,b,c,stack,_⟩ := h.start.enter
  rw [h.cpu]
  refine ⟨path,ret,stack,?_,?_,congrArg (fun v => (⟨v,32⟩ : Region)) c⟩
  · have eq := congrArg (fun v => (⟨v,32⟩ : Region)) a
    cases p <;> exact eq
  · have eq := congrArg (fun v => (⟨v,32⟩ : Region)) b
    cases p <;> exact eq

theorem Site.write (h : Site ctx r n i p s) (ready : Ready r cap n) (lt : i < n)
    (args : Arguments r n i p s.mem x y) :
    Write r n i p s.mem (Multiply.out h.call.cpu).mem (x*y) := by
  obtain ⟨_,_,_,a,b,c⟩ := h.enter
  have input := args.keep ready lt h.start.positive h.keeps
  apply Write.before _ h.keeps
  exact Multiply.stored h.call x y (by rw [a];exact input.fst)
    (by rw [b];exact input.snd) c h.away

theorem Site.pair (h : Site ctx r n i p s) (g : Site ctx r n i p t)
    (stack : s.reg 2 = t.reg 2) :
    headLog ctx p s = headLog ctx p t ∧
      ∃ body, Multiply.Run h.call body ∧ Multiply.Run g.call body := by
  obtain ⟨_,ret,sp,a,b,c⟩ := h.enter
  obtain ⟨_,ret',sp',a',b',c'⟩ := g.enter
  refine ⟨h.start.trace g.start stack,?_⟩
  exact Multiply.pair h.call g.call (sp.trans (stack.trans sp'.symm))
    (congrArg Region.base (a.trans a'.symm)) (congrArg Region.base (b.trans b'.symm))
    (congrArg Region.base (c.trans c'.symm)) (ret.trans ret'.symm)

#print axioms Site.keeps
#print axioms Site.enter
#print axioms Site.write
#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
