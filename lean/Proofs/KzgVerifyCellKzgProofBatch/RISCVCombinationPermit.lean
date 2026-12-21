import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationFrame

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

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Linear (Header)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : CPU} {z : Header} {log : Events}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args before

open EthLib.Cryptography.Bls (Fr)
open Table (Prefix)

def firstHeader (l : Layout) (v : Input) (_a : Values) (u : CPU) : Header :=
  Linear.separate l v ((stack u).body + 80#64)

structure Permit (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : CPU) where
  rights : Grants c .proofs s
  child : Child.Access rom (launch c .proofs s) v.commitments.size (firstHeader l v a u).size
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(Linear.pool l v).Contains q →
    ¬(Linear.output .proofs l v).Contains q → ¬child.rights.exclusive q
  saved : ∀ q, (stack u).localFrame.Contains q → ¬child.rights.exclusive q

variable {p : Prefix} {x : Fr}

theorem Permit.site (g : Permit c rom l v a u s) (d : Powers.Done c l v (stack u) p x s)
    (ok : Values.Valid v cs es ps a) (data : Linear.Data .proofs l v a s.mem) :
    ∃ j : Site c rom .proofs l v a (firstHeader l v a u) u s, Frame j := by
  have setup := first d data ok g.rights
  have eq : firstHeader l v a u = header .proofs l v a s := by
    rw [header,countPtr,before_sp,d.bank.sp]; rfl
  exact ⟨⟨setup,eq,g.child⟩,g.outside,g.saved⟩

theorem first_same (l : Layout) (v : Input) (a : Values) (same : stack u = stack w) :
    firstHeader l v a u = firstHeader l v a w := by
  rw [firstHeader,firstHeader,same]

structure Combined (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : CPU) (front log : Events) (t : CPU) where
  site : Site c rom .proofs l v a (firstHeader l v a u) u s
  frame : Frame site
  path : Path c s front (launch c .proofs s)
  cost : front.length = steps .proofs
  body : Child.Run site.child log t

theorem Permit.pair (g : Permit c rom l v a u s) (e : Permit c rom l v a w t)
    (left : Powers.Done c l v (stack u) p x s) (right : Powers.Done c l v (stack w) p x t)
    (ok : Values.Valid v cs es ps a) (same : stack u = stack w)
    (one : Linear.Data .proofs l v a s.mem) (two : Linear.Data .proofs l v a t.mem) :
    ∃ front log m n, Nonempty (Combined c rom l v a u s front log m) ∧
      Nonempty (Combined c rom l v a w t front log n) := by
  obtain ⟨j,f⟩ := g.site left ok one
  have r := e.site right ok two
  have eq := first_same l v a same
  rw [← eq] at r
  obtain ⟨i,h⟩ := r
  obtain ⟨xs,log,m,n,first,second,len,body,other⟩ := j.paired i ok same
  refine ⟨xs,log,m,n,⟨⟨j,f,first,len,body⟩⟩,?_⟩
  have pack : ∃ z, z = firstHeader l v a w ∧
      ∃ r : Site c rom .proofs l v a z w t, Frame r ∧ Child.Run r.child log n :=
    ⟨_,eq,i,h,other⟩
  obtain ⟨_,rfl,r,frame,run⟩ := pack
  exact ⟨⟨r,frame,second,len,run⟩⟩

#print axioms Permit.site
#print axioms first_same
#print axioms Permit.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
