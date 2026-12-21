import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationChild
import Proofs.KzgVerifyCellKzgProofBatch.LinearStack
import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationLaunch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

variable {c : Context} {k : Linear} {s t : State} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.ARM64 (request Rom)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Linear (Filled Header)

def header (k : Linear) (l : Layout) (v : Input) (a : Values) (_s : State) : Header :=
  Linear.native k l v a.points.size

structure Setup (c : Context) (k : Linear) (l : Layout) (v : Input) (a : Values)
    (u s : State) : Prop where
  start : Start c k s
  space : l.Space v (stack u)
  sp : s.sp = (stack u).body
  pt : points s k = (k.request l v a.points.size).points
  sc : scalars s k = (k.request l v a.points.size).scalars
  dst : dest s k = (k.request l v a.points.size).result
  buf : word s 80 = (Linear.pool l v).base
  len : count s k = BitVec.ofNat 64 (Linear.count v.commitments.size a.points.size k)
  data : Linear.Data k l v a s.mem

variable {u w : State} {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args

theorem entered (s : State) (c : Context) (k : Linear) (n size : Nat) :
    request (Calls.entered (call k) c.base s) n size = request s n size := by
  simp (config := {decide := true}) [request,Calls.entered,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]

theorem Setup.request_eq (h : Setup c k l v a u s) :
    request (launch c k s) (Linear.count v.commitments.size a.points.size k) (header k l v a s).size =
      (header k l v a s).request k l v a.points.size := by
  obtain ⟨_,_,r0,r1,r2,r3,r4,_⟩ := effect k s h.start.read h.start.write
  rw [launch,entered,request,r0,r1,r2,r3,r4,h.pt,h.sc,h.dst,h.buf,Linear.native_base k l v a.points.size]
  rfl

theorem Setup.memory (h : Setup c k l v a u s) :
    (args k s).mem =
      Linear.write l v (Linear.count v.commitments.size a.points.size k) s.mem := by
  obtain ⟨_,_,_,_,_,_,_,mem⟩ := effect k s h.start.read h.start.write
  rw [mem,h.buf,h.len]
  exact Linear.write_eq _ _ _ _

theorem Setup.filled (h : Setup c k l v a u s) (ok : Values.Valid v cs es ps a) :
    Filled k l v a (header k l v a s) (launch c k s).mem := by
  change Filled k l v a (header k l v a s) (args k s).mem
  rw [h.memory]
  exact h.data.written ok h.space.valid

theorem Setup.room (_h : Setup c k l v a u s) (_ok : Values.Valid v cs es ps a) :
    37160 + 32*Linear.count v.commitments.size a.points.size k ≤ (header k l v a s).size :=
  Nat.le_refl _

#print axioms entered
#print axioms Setup.request_eq
#print axioms Setup.memory
#print axioms Setup.filled
#print axioms Setup.room
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
