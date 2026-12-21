import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationFirst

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

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Crypto.Baseline (Authority BorrowScope)
open Linear (Header Filled)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : CPU} {z : Header}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

namespace Child

noncomputable def context (rights : BorrowScope) (s : CPU) (n size : Nat) :
    G1Lincomb.RISCV64.Context :=
  ⟨Crypto.BlsFp6Mul.RISCV64.view rights s,n,size⟩

structure Access (rom : Rom) (s : CPU) (n size : Nat) where
  rights : BorrowScope
  loaded : Crypto.RISCV64.Linked.Loaded (G1Lincomb.RISCV64.images s) s.mem
  placed : ∀ i : G1Lincomb.RISCV64.Piece, Crypto.RISCV64.SailPort.ChunkCodePlacement
    ((G1Lincomb.RISCV64.images s).bytes i) ((G1Lincomb.RISCV64.images s).address i) s.mem
  ready : G1Lincomb.RISCV64.Ready (context rights s n size)
    (Crypto.BlsFp6Mul.RISCV64.view rights s)
  live : G1Lincomb.RISCV64.Live s
  link : G1Lincomb.RISCV64.Link (context rights s n size)
  code : G1Lincomb.RISCV64.Installed rom (context rights s n size)

end Child

structure Site (c : Context) (rom : Rom) (k : Linear) (l : Layout) (v : Input) (a : Values)
    (z : Header) (u s : CPU) where
  setup : Setup c k l v a u s
  eq : z = header k l v a s
  access : Child.Access rom (launch c k s) (Linear.count v.commitments.size a.points.size k) z.size

attribute [local irreducible] args before

def Site.child (j : Site c rom k l v a z u s) :
    Child.Call rom k l v a z (launch c k s) := by
  refine ⟨j.access.rights,?_,j.access.ready,j.access.live,j.access.link,j.access.code⟩
  rw [j.eq]
  exact j.setup.request_eq

theorem Setup.launched (h : Setup c k l v a u s) :
    (launch c k s).reg 2 = (stack u).body ∧
    (launch c k s).pc = CellRoutine.target (call k) c.base ∧
    (launch c k s).reg 1 =
      CellRoutine.link 4 (call k) c.base := by
  have st := (effect k s).1.1.trans (before_sp k s)
  have edge (y : CPU) :
      let z := Calls.entered (call k) c.base y
      z.reg 2 = y.reg 2 ∧ z.reg 1 = CellRoutine.link 4 (call k) c.base := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  exact ⟨(edge (args k s)).1.trans (st.trans h.sp),rfl,(edge (args k s)).2⟩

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
    (stack0.trans stack1.symm) (pc0.trans pc1.symm)
    (j.filled ok) (r.filled ok)
  exact ⟨xs,log,m,n,left,right,len,run0,run1⟩

#print axioms Site.child
#print axioms Setup.launched
#print axioms Site.filled
#print axioms Site.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
