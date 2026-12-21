import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationChild
import Proofs.KzgVerifyCellKzgProofBatch.LinearStack
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationLaunch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (Access)

variable {c : Context} {k : Linear} {s t : CPU} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.RISCV64 (request Rom)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Linear (Filled Header)

def header (k : Linear) (l : Layout) (v : Input) (_a : Values) (s : CPU) : Header :=
  Linear.separate l v (countPtr (before k s) k)

structure Setup (c : Context) (k : Linear) (l : Layout) (v : Input) (a : Values)
    (u s : CPU) : Prop where
  start : Start c k s
  space : l.Space v (stack u)
  sp : s.reg 2 = (stack u).body
  pt : points (before k s) k = (k.request l v a.points.size).points
  sc : scalars (before k s) k = (k.request l v a.points.size).scalars
  dst : dest (before k s) k = (k.request l v a.points.size).result
  buf : (before k s).reg 18 = (Linear.pool l v).base
  extent : (before k s).reg 20 = BitVec.ofNat 64 (39208 + 32*v.commitments.size)
  ptr : (Region.mk (countPtr (before k s) k) 8).Valid
  free : (Region.mk (countPtr (before k s) k) 8).Disjoint (l.scratch v)
  len : (before k s).mem.read64 (countPtr (before k s) k) =
    BitVec.ofNat 64 (Linear.count v.commitments.size a.points.size k)
  data : Linear.Data k l v a (before k s).mem

variable {u w : CPU} {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args before

theorem entered (s : CPU) (c : Context) (k : Linear) (n size : Nat) :
    request (Calls.entered (call k) c.base s) n size = request s n size := by
  simp (config := {decide := true}) [request,Calls.entered,CPU.put,CPU.reg]

theorem Setup.request_eq (h : Setup c k l v a u s) :
    request (launch c k s) (Linear.count v.commitments.size a.points.size k) (header k l v a s).size =
      (header k l v a s).request k l v a.points.size := by
  obtain ⟨_,_,r0,r1,r2,r3,r4,_⟩ := effect k s
  change (args k s).reg 10#5 = _ at r0
  change (args k s).reg 11#5 = _ at r1
  change (args k s).reg 12#5 = _ at r2
  change (args k s).reg 13#5 = _ at r3
  change (args k s).reg 14#5 = _ at r4
  rw [launch,entered,request,r0,r1,r2,r3,r4,h.pt,h.sc,h.dst,h.buf]
  simp only [header,Linear.Header.request,Linear.separate,Linear.buffer]
  rfl

theorem Setup.memory (h : Setup c k l v a u s) :
    (args k s).mem =
      Linear.reserve l v (before k s).mem := by
  obtain ⟨_,_,_,_,_,_,_,mem⟩ := effect k s
  rw [mem,h.buf,h.extent]
  rfl

theorem Setup.filled (h : Setup c k l v a u s) (ok : Values.Valid v cs es ps a) :
    Filled k l v a (header k l v a s) (launch c k s).mem := by
  change Filled k l v a (header k l v a s) (args k s).mem
  rw [h.memory]
  exact h.data.reserved ok h.space.valid h.ptr h.free h.len

theorem Setup.room (_h : Setup c k l v a u s) (ok : Values.Valid v cs es ps a) :
    37160 + 32*Linear.count v.commitments.size a.points.size k ≤ (header k l v a s).size :=
  Linear.sufficient k (Linear.lengths ok k).1 _ _

#print axioms entered
#print axioms Setup.request_eq
#print axioms Setup.memory
#print axioms Setup.filled
#print axioms Setup.room
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
