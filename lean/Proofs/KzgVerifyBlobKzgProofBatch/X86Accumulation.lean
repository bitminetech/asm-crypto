import Proofs.KzgVerifyBlobKzgProofBatch.X86Weighting
import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferencePair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Accumulation
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.G1Lincomb.X86_64 (Rom instructionBound)
open Transcript (Randomized)
open Differences (Sums)

structure Trace where
  weights : Weighting.Trace
  points : DifferenceStage.Trace
  sum : LinearStage.Trace

def Trace.steps (tr : Trace) := tr.weights.steps + tr.points.steps + tr.sum.steps

def limit (ctx : Context) (n : Nat) :=
  Weighting.limit n + DifferenceStage.limit ctx n + (20 + instructionBound n)

structure Support (ctx : Context) (rom : Rom) (v : Input) (r : Region) (a : Batch) (s : Cpu) where
  weights : Weighting.Support ctx rom v r a s
  points : ∀ {l i}, Weighting.Run ctx rom v r a s l i → DifferenceStage.Support ctx v r i
  sum : ∀ {l i k j}, Weighting.Run ctx rom v r a s l i →
    DifferenceStage.Run ctx v r 0 i k j → LinearStage.Site ctx rom .differences r v.blobs.size j

inductive Run (ctx : Context) (rom : Rom) (v : Input) (r : Region) (a : Batch) (s : Cpu) :
    Trace → Cpu → Prop where
  | mk {l i k j d u} (weights : Weighting.Run ctx rom v r a s l i)
      (points : DifferenceStage.Run ctx v r 0 i k j)
      (sum : LinearStage.Run ctx rom .differences r v.blobs.size a j d u) :
    Run ctx rom v r a s ⟨l,k,d⟩ u

variable {ctx : Context} {rom : Rom} {v : Input} {r : Region} {a : Batch} {s t u : Cpu}

theorem Run.result {tr : Trace} (h : Run ctx rom v r a s tr u) (ready : Ready r v.capacity v.blobs.size) :
    Sums v r (byteView u.mem) a ∧ u.rip = LinearStage.link ctx .differences ∧
    PointArgs.sp u = PointArgs.sp s ∧ tr.steps ≤ limit ctx v.blobs.size := by
  cases h with
  | mk weights points sum =>
    obtain ⟨init,_,si,ci⟩ := weights.result ready
    obtain ⟨rows,_,sj,cj⟩ := points.result ready (Progress.start init)
    obtain ⟨value,pos,su,cu⟩ := sum.last ready rows
    exact ⟨value,pos,su.trans (sj.trans si),Nat.add_le_add (Nat.add_le_add ci cj) cu⟩

theorem Support.pair (h : Support ctx rom v r a s) (g : Support ctx rom v r a t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Randomized v r (byteView s.mem) a) (right : Randomized v r (byteView t.mem) a) :
    ∃ tr u z, Run ctx rom v r a s tr u ∧ Run ctx rom v r a t tr z := by
  obtain ⟨_,_,_,p,q⟩ := h.weights.pair g.weights ready stack left right
  obtain ⟨pw,_,ps,_⟩ := p.result ready
  obtain ⟨qw,_,qs,_⟩ := q.result ready
  have st := ps.trans (stack.trans qs.symm)
  obtain ⟨_,_,_,b,c⟩ := (h.points p).pair (g.points q) ready st pw qw
  obtain ⟨bi,_,bs,_⟩ := b.result ready (Progress.start pw)
  obtain ⟨ci,_,cs,_⟩ := c.result ready (Progress.start qw)
  obtain ⟨_,u,z,d,e⟩ := (h.sum p b).last_pair (g.sum q c) ready (bs.trans (st.trans cs.symm)) bi ci
  exact ⟨_,u,z,.mk p b d,.mk q c e⟩

#print axioms Run.result
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Accumulation
