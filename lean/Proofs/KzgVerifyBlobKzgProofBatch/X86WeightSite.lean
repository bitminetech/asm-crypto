import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightStart
import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightMul
import Proofs.KzgVerifyBlobKzgProofBatch.WeightOperands
import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion scratchRegion)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)
open Weights (cell left right Arguments Write)
open Records (Context Events)

def target (ctx : Context) (p : Bool) :=
  Dispatch.target ctx.profile (WeightArgs.call p) ctx.base
def link (ctx : Context) (p : Bool) :=
  Dispatch.link 5 (WeightArgs.call p) ctx.base
def entry (ctx : Context) (p : Bool) (s : Cpu) :=
  WeightArgs.launch p ctx.profile ctx.base s
def headLog (ctx : Context) (p : Bool) (s : Cpu) :=
  WeightArgs.fullLog p ctx.profile s

structure Setup (dest : Address) (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu) where
  start : WeightArgs.Start p r n i ctx.profile ctx.base ctx.adx ctx.auth s
  call : Invocation dest
  cpu : call.cpu = entry ctx p s
  authority : call.authority = ctx.auth
  away : (scratchRegion call.cpu).Disjoint r

abbrev Site (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu) :=
  Setup (target ctx p) ctx r n i p s

variable {ctx : Context} {r : Region} {n i cap : Nat} {p : Bool} {s t : Cpu}
    {x y : Fr} {log : Multiply.Log}

theorem Site.keeps (h : Site ctx r n i p s) (q : Address) (hit : r.Contains q) :
    (byteView h.call.cpu.mem).cells q = (byteView s.mem).cells q := by
  rw [h.cpu,entry,h.start.enter.2.2.2.2.2.2.2.1,Crypto.X86_64.byteView_write64]
  exact BlsPairingCheck.outside_store _ _ h.start.safe q (fun bad => h.start.free q ⟨bad,hit⟩)

theorem Site.enter (h : Site ctx r n i p s) :
    Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (headLog ctx p s) h.call.cpu ∧
    h.call.cpu.mem.readSize .q (PointArgs.sp h.call.cpu) = link ctx p ∧ PointArgs.sp h.call.cpu = PointArgs.sp s - 8#64 ∧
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
    (args : Arguments r n i p (byteView s.mem) x y) :
    Write r n i p (byteView s.mem) (byteView (Multiply.out h.call.cpu).mem) (x*y) := by
  obtain ⟨_,_,_,a,b,c⟩ := h.enter
  have input := args.keep ready lt h.start.positive h.keeps
  apply Write.before _ h.keeps
  exact Multiply.stored h.call x y (by rw [a];exact input.fst)
    (by rw [b];exact input.snd) c h.away

theorem Site.pair (h : Site ctx r n i p s) (g : Site ctx r n i p t)
    (stack : PointArgs.sp s = PointArgs.sp t) :
    headLog ctx p s = headLog ctx p t ∧
      ∃ body, Multiply.Run h.call body ∧ Multiply.Run g.call body := by
  obtain ⟨_,ret,sp,a,b,c⟩ := h.enter
  obtain ⟨_,ret',sp',a',b',c'⟩ := g.enter
  refine ⟨h.start.trace g.start stack,?_⟩
  exact Multiply.pair h.call g.call (sp.trans ((congrArg (· - 8#64) stack).trans sp'.symm))
    (congrArg Region.base (a.trans a'.symm)) (congrArg Region.base (b.trans b'.symm))
    (congrArg Region.base (c.trans c'.symm))

#print axioms Site.keeps
#print axioms Site.enter
#print axioms Site.write
#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
