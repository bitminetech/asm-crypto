import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearAdvance

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Weighting
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom instructionBound)
open Transcript (Randomized)
open Weights (Weighted)

structure Trace where
  powers : Seed.Trace
  first : LinearStage.Segment
  products : WeightStage.Trace
  second : LinearStage.Segment

def Trace.steps (tr : Trace) :=
  tr.powers.steps + tr.first.steps + tr.products.steps + tr.second.steps

def limit (n : Nat) :=
  34 + WeightStage.limit (n-1) + (24 + instructionBound n) +
    WeightStage.limit n + (24 + instructionBound n)

structure Support (ctx : Context) (rom : Rom) (v : Input) (r : Region) (a : Batch) (s : Cpu) where
  seed : Seed.Support ctx v r s
  first : ∀ {l i}, Seed.Run ctx v r a s l i → LinearStage.Setup ctx rom false v r a i
  products : ∀ {l i b j}, Seed.Run ctx v r a s l i →
    LinearStage.Advance ctx rom false v r a i b j → WeightStage.Support ctx v r true 0 j
  second : ∀ {l i b j c k}, Seed.Run ctx v r a s l i →
    LinearStage.Advance ctx rom false v r a i b j →
    WeightStage.Complete ctx v r true a 0 j c k → LinearStage.Setup ctx rom true v r a k

inductive Run (ctx : Context) (rom : Rom) (v : Input) (r : Region) (a : Batch) (s : Cpu) :
    Trace → Cpu → Prop where
  | mk {l i b j c k d u} (seed : Seed.Run ctx v r a s l i)
      (first : LinearStage.Advance ctx rom false v r a i b j)
      (products : WeightStage.Complete ctx v r true a 0 j c k)
      (second : LinearStage.Advance ctx rom true v r a k d u) :
      Run ctx rom v r a s ⟨l,b,c,d⟩ u

variable {ctx : Context} {rom : Rom} {v : Input} {r : Region} {a : Batch} {s t u : Cpu}

theorem Run.result {tr : Trace} (h : Run ctx rom v r a s tr u) (ready : Ready r v.capacity v.blobs.size) :
    Weighted v r (byteView u.mem) a ∧ u.rip = ctx.base + 1012#64 ∧
    PointArgs.sp u = PointArgs.sp s ∧ tr.steps ≤ limit v.blobs.size := by
  cases h with
  | mk seed first products second =>
    obtain ⟨init,_,si,ci⟩ := seed.result ready
    obtain ⟨_,_,sj,cj⟩ := first.result ready init
    obtain ⟨value,pos,su,cu⟩ := second.result ready products.invariant
    refine ⟨value,pos,su.trans (products.stack.trans (sj.trans si)),?_⟩
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ci cj) products.cost) cu

theorem Support.pair (h : Support ctx rom v r a s) (g : Support ctx rom v r a t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Randomized v r (byteView s.mem) a) (right : Randomized v r (byteView t.mem) a) :
    ∃ tr u z, Run ctx rom v r a s tr u ∧ Run ctx rom v r a t tr z := by
  obtain ⟨_,_,_,p,q⟩ := h.seed.pair g.seed ready stack left right
  obtain ⟨pw,_,ps,_⟩ := p.result ready
  obtain ⟨qw,_,qs,_⟩ := q.result ready
  have st := ps.trans (stack.trans qs.symm)
  obtain ⟨_,_,_,b,b'⟩ := (h.first p).pair (g.first q) ready st pw qw
  obtain ⟨bi,_,bs,_⟩ := b.result ready pw
  obtain ⟨bi',_,bs',_⟩ := b'.result ready qw
  have st' := bs.trans (st.trans bs'.symm)
  obtain ⟨_,_,_,c,c'⟩ := (h.products p b).pair (g.products q b') ready st' (a := a) bi bi'
  obtain ⟨_,u,z,d,d'⟩ := (h.second p b c).pair (g.second q b' c') ready
    (c.stack.trans (st'.trans c'.stack.symm)) c.invariant c'.invariant
  exact ⟨_,u,z,.mk p b c d,.mk q b' c' d'⟩

#print axioms Run.result
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Weighting
