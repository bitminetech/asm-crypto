import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationFirst

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {k : Linear} {s t : Cpu} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Crypto.Baseline (Authority BorrowScope)
open Linear (Header Filled)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : Cpu} {z : Header}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

namespace Child

noncomputable def context (adx : Bool) (auth : Authority) (s : Cpu) (n size : Nat) :
    G1Lincomb.X86_64.Context :=
  ⟨s,n,size,adx,auth⟩

structure Access (rom : Rom) (parent : Authority) (adx : Bool) (s : Cpu) (n size : Nat) where
  auth : Authority
  subscope : ∀ {sc : BorrowScope}, Crypto.HMACSHA256.X86_64.ScopedAuthority sc parent →
    Crypto.HMACSHA256.X86_64.ScopedAuthority sc auth
  ready : G1Lincomb.X86_64.Ready (context adx auth s n size)
    (s)
  live : G1Lincomb.X86_64.Live s
  link : G1Lincomb.X86_64.Link (context adx auth s n size)
  code : G1Lincomb.X86_64.Installed rom (context adx auth s n size)

end Child

structure Site (c : Context) (rom : Rom) (k : Linear) (l : Layout) (v : Input) (a : Values)
    (z : Header) (u s : Cpu) where
  setup : Setup c k l v a u s
  eq : z = header k l v a s
  access : Child.Access rom c.auth c.adx (launch c k s) (Linear.count v.commitments.size a.points.size k) z.size

attribute [local irreducible] args

def Site.child (j : Site c rom k l v a z u s) :
    Child.Call rom k l v a z (launch c k s) := by
  refine ⟨c.adx,j.access.auth,?_,j.access.ready,j.access.live,j.access.link,j.access.code⟩
  rw [j.eq]
  exact j.setup.request_eq

theorem Setup.launched (h : Setup c k l v a u s) :
    (launch c k s).regs.get .rsp = (stack u).body - 8#64 ∧
    (launch c k s).rip = CellRoutine.target (call k) c.base ∧
    (launch c k s).mem.readSize .q ((launch c k s).regs.get .rsp) =
      CellRoutine.link 5 (call k) c.base := by
  have st := (effect k s h.start.live).1.1
  simp (config := {decide := true}) [launch,Calls.entered,st,h.sp,
    Crypto.X86_64.read64_write64]

theorem Site.filled (j : Site c rom k l v a z u s) (ok : Values.Valid v cs es ps a) :
    Filled k l v a z (byteView (launch c k s).mem) := by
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
    (stack0.trans stack1.symm) (pc0.trans pc1.symm) rfl
    (j.filled ok) (r.filled ok)
  exact ⟨xs,log,m,n,left,right,len,run0,run1⟩

#print axioms Site.child
#print axioms Setup.launched
#print axioms Site.filled
#print axioms Site.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
