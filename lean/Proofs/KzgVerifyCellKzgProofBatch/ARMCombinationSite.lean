import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationFirst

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

open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Crypto.Baseline (Authority BorrowScope)
open Linear (Header Filled)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : State} {z : Header}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

namespace Child

noncomputable def context (rights : BorrowScope) (s : State) (n size : Nat) :
    G1Lincomb.ARM64.Context :=
  ⟨Crypto.BlsFp12Mul.ARM64.view rights s,n,size⟩

structure Access (rom : Rom) (s : State) (n size : Nat) where
  rights : BorrowScope
  ready : G1Lincomb.ARM64.Ready (context rights s n size)
    (Crypto.BlsFp12Mul.ARM64.view rights s)
  live : G1Lincomb.ARM64.Live s
  link : G1Lincomb.ARM64.Link (context rights s n size)
  code : G1Lincomb.ARM64.Installed rom (context rights s n size)

end Child

structure Site (c : Context) (rom : Rom) (k : Linear) (l : Layout) (v : Input) (a : Values)
    (z : Header) (u s : State) where
  setup : Setup c k l v a u s
  eq : z = header k l v a s
  access : Child.Access rom (launch c k s) (Linear.count v.commitments.size a.points.size k) z.size

attribute [local irreducible] args

def Site.child (j : Site c rom k l v a z u s) :
    Child.Call rom k l v a z (launch c k s) := by
  refine ⟨j.access.rights,?_,j.access.ready,j.access.live,j.access.link,j.access.code⟩
  rw [j.eq]
  exact j.setup.request_eq

theorem Setup.launched (h : Setup c k l v a u s) :
    (launch c k s).sp = (stack u).body ∧
    (launch c k s).pc = CellRoutine.target (call k) c.base ∧
    (launch c k s).readReg64 .lr =
      CellRoutine.link 4 (call k) c.base := by
  have st := (effect k s h.start.read h.start.write).1.1
  exact ⟨st.trans h.sp,rfl,rfl⟩

theorem Site.filled (j : Site c rom k l v a z u s) (ok : Values.Valid v cs es ps a) :
    Filled k l v a z (launch c k s).mem := by
  rw [j.eq]
  exact j.setup.filled ok

theorem Site.paired (j : Site c rom k l v a z u s) (r : Site c rom k l v a z w t)
    (ok : Values.Valid v cs es ps a) (same : stack u = stack w) :
    ∃ xs log m n, Path c s xs (launch c k s) ∧ Path c t xs (launch c k t) ∧
      xs.length = steps k ∧ Child.Run j.child log m ∧ Child.Run r.child log n := by
  have sp := j.setup.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans r.setup.sp.symm)
  obtain ⟨xs,left,right,len⟩ := j.setup.start.paired r.setup.start sp
    (j.setup.buf.trans r.setup.buf.symm)
  obtain ⟨stack0,pc0,ret0⟩ := j.setup.launched
  obtain ⟨stack1,pc1,ret1⟩ := r.setup.launched
  rw [same] at stack0
  have space : 37160 + 32*Linear.count v.commitments.size a.points.size k ≤ z.size := by
    rw [j.eq]
    exact j.setup.room ok
  obtain ⟨log,m,n,run0,run1⟩ := j.child.pair r.child ok space
    (stack0.trans stack1.symm) (pc0.trans pc1.symm) (ret0.trans ret1.symm)
    (j.filled ok) (r.filled ok)
  exact ⟨xs,log,m,n,left,right,len,run0,run1⟩

#print axioms Site.child
#print axioms Setup.launched
#print axioms Site.filled
#print axioms Site.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
