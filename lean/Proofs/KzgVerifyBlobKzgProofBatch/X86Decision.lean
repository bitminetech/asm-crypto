import Proofs.KzgVerifyBlobKzgProofBatch.X86PairRun
import Proofs.KzgVerifyBlobKzgProofBatch.X86Accumulation

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Decision
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)



open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Differences (pairs NativePacket Sums)
open Crypto.BlsPairingCheck.X86_64 (buffers Begin Inputs SamePublic Outcome instructionBound)
open Crypto.Kzg.BatchImages.Workspace (slot)

open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Transcript (Randomized)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

structure Trace where
  sums : Accumulation.Trace
  build : PacketBuild.Trace
  check : Pairing.Trace

def Trace.steps (tr : Trace) := tr.sums.steps + tr.build.steps + tr.check.steps

def limit (ctx : Context) (n : Nat) :=
  Accumulation.limit ctx n + PacketBuild.limit ctx + (8 + instructionBound 2)

structure Support (ctx : Context) (rom : Rom) (v : Input) (r : Region) (cfg out : Address)
    (a : Batch) (s : Cpu) where
  sums : Accumulation.Support ctx rom v r a s
  build : ∀ {l i}, Accumulation.Run ctx rom v r a s l i → PacketBuild.Setup ctx v r cfg out i
  check : ∀ {l i k j}, Accumulation.Run ctx rom v r a s l i →
    PacketBuild.Run ctx v r cfg out i k j → Pairing.Setup ctx r cfg out j

inductive Run (ctx : Context) (rom : Rom) (v : Input) (r : Region) (cfg out : Address)
    (a : Batch) (s : Cpu) : Trace → Cpu → Prop where
  | mk {l i k j e u} (sums : Accumulation.Run ctx rom v r a s l i)
      (build : PacketBuild.Run ctx v r cfg out i k j)
      (check : Pairing.Run ctx r cfg out j e u) : Run ctx rom v r cfg out a s ⟨l,k,e⟩ u

variable {ctx : Context} {rom : Rom} {v : Input} {r : Region} {cfg out : Address}
    {s t u : Cpu} {a : Batch} {tr : Trace}

theorem Run.result (h : Run ctx rom v r cfg out a s tr u) (ready : Ready r v.capacity v.blobs.size) :
    u.rip = ctx.base + 2268#64 ∧ PointArgs.sp u = PointArgs.sp s ∧
    tr.steps ≤ limit ctx v.blobs.size ∧
    ∃ b, reference v = (0,some b) ∧ (byteView u.mem).read64 out = if b then 1 else 0 := by
  cases h with
  | mk sums build check =>
    obtain ⟨first,_,si,ci⟩ := sums.result ready
    obtain ⟨_,sj,inputs,cj⟩ := build.result ready first
    obtain ⟨pos,sk,answer,ck⟩ := check.result ready inputs
    exact ⟨pos,sk.trans (sj.trans si),Nat.add_le_add (Nat.add_le_add ci cj) ck,
      _,first.agree,answer⟩

theorem Support.pair (h : Support ctx rom v r cfg out a s) (g : Support ctx rom v r cfg out a t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Randomized v r (byteView s.mem) a) (right : Randomized v r (byteView t.mem) a) :
    ∃ tr u z, Run ctx rom v r cfg out a s tr u ∧ Run ctx rom v r cfg out a t tr z := by
  obtain ⟨_,_,_,p,q⟩ := h.sums.pair g.sums ready stack left right
  obtain ⟨pw,_,ps,_⟩ := p.result ready
  obtain ⟨qw,_,qs,_⟩ := q.result ready
  have st := ps.trans (stack.trans qs.symm)
  obtain ⟨_,_,_,b,c⟩ := (h.build p).pair (g.build q) ready st pw qw
  obtain ⟨_,bs,bi,_⟩ := b.result ready pw
  obtain ⟨_,cs,ci,_⟩ := c.result ready qw
  obtain ⟨_,u,z,d,e⟩ := (h.check p b).pair (g.check q c) ready (bs.trans (st.trans cs.symm)) bi ci
  exact ⟨_,u,z,.mk p b d,.mk q c e⟩

#print axioms Run.result
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Decision
