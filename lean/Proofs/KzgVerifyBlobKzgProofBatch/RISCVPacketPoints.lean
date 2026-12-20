import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlipStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaPointStage

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Differences (Copied Flipped Added)

structure Setup (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : CPU) where
  flip : Flip.Setup ctx v r cfg out s
  add : ∀ {e t}, Flip.Enter ctx v r cfg out s e t → PointFront.SumSetup ctx r v.blobs.size 0 true t

structure Trace where
  flip : Flip.Trace
  add : PointFront.Trace

def Trace.steps (tr : Trace) := tr.flip.steps + tr.add.steps
def limit (ctx : Context) := (8 + 359) + (8 + PointAdd.limit ctx)

inductive Run (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : CPU) :
    Trace → CPU → Prop where
  | mk {e t k u} (flip : Flip.Enter ctx v r cfg out s e t)
      (add : PointFront.SumRun ctx r v.blobs.size 0 true t k u) :
    Run ctx v r cfg out s ⟨e,k⟩ u

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address} {s t u : CPU} {a : Batch}

theorem sum {tr : PointFront.Trace} (h : PointFront.SumRun ctx r v.blobs.size 0 true s tr u)
    (ready : Ready r v.capacity v.blobs.size) (before : Flipped v r s.mem a) :
    u.pc = PointAdd.link ctx true ∧ u.reg 2 = s.reg 2 ∧
    Added v r u.mem a ∧ tr.steps ≤ 8 + PointAdd.limit ctx := by
  cases h with
  | mk site path effect bound =>
    have pre := before.leading ready (Differences.Leading.all (x := 525368)
      ready (by have := ready.space;omega) site.keeps) le_rfl (by have := ready.space;omega)
    refine ⟨effect.pc,?_,pre.add ready effect.value effect.frame,
      Nat.add_le_add (PointFront.length ctx _ _) bound⟩
    exact effect.sp.trans site.stack

theorem Run.result {tr : Trace} (h : Run ctx v r cfg out s tr u)
    (ready : Ready r v.capacity v.blobs.size) (before : Copied v r s.mem a) :
    u.pc = PointAdd.link ctx true ∧ u.reg 2 = s.reg 2 ∧
    Added v r u.mem a ∧ tr.steps ≤ limit ctx := by
  cases h with
  | mk flip add =>
    obtain ⟨_,si,mid,ci⟩ := flip.result ready before
    obtain ⟨pc,sj,done,cj⟩ := sum add ready mid
    exact ⟨pc,sj.trans si,done,Nat.add_le_add ci cj⟩

theorem Setup.pair (h : Setup ctx v r cfg out s) (g : Setup ctx v r cfg out t)
    (ready : Ready r v.capacity v.blobs.size) (same : s.reg 2 = t.reg 2)
    (left : Copied v r s.mem a) (right : Copied v r t.mem a) :
    ∃ tr u z, Run ctx v r cfg out s tr u ∧ Run ctx v r cfg out t tr z := by
  obtain ⟨_,_,_,l,k⟩ := h.flip.pair g.flip ready same
  obtain ⟨_,ls,li,_⟩ := l.result ready left
  obtain ⟨_,ks,ki,_⟩ := k.result ready right
  obtain ⟨_,u,z,b,c⟩ := (h.add l).pair (g.add k) ready (ls.trans (same.trans ks.symm))
    li.inputs ki.inputs
  exact ⟨_,u,z,.mk l b,.mk k c⟩

#print axioms sum
#print axioms Run.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints
