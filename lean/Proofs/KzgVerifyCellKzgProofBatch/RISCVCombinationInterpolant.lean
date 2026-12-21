import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationThird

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

attribute [local irreducible] args

open EthLib.Cryptography.Bls (Fr)
open Table (Prefix)

def thirdHeader (c : Context) (l : Layout) (v : Input) (_a : Values) (_u : CPU) : Header :=
  Linear.separate l v (c.base + 1400#64)

structure InterpolantPermit (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : CPU) where
  valid : (Region.mk (c.base + 1400#64) 8).Valid
  free : (Region.mk (c.base + 1400#64) 8).Disjoint (l.scratch v)
  size : s.mem.read64 (c.base + 1400#64) = 64
  rights : Grants c .interpolant s
  child : Child.Access rom (launch c .interpolant s) 64 (thirdHeader c l v a u).size
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(Linear.pool l v).Contains q →
    ¬(Linear.output .interpolant l v).Contains q → ¬child.rights.exclusive q
  saved : ∀ q, (stack u).localFrame.Contains q → ¬child.rights.exclusive q

variable {p : Prefix}

theorem InterpolantPermit.site (g : InterpolantPermit c rom l v a u s) (d : Integrate.Done c l v p a es u s)
    (key : s.reg 9 = l.settings) (keysum : s.reg 26 = (Accumulator.area l v).base)
    (_ok : Values.Valid v cs es ps a) (data : Linear.Data .interpolant l v a s.mem) :
    ∃ j : Site c rom .interpolant l v a (thirdHeader c l v a u) u s, Frame j := by
  have setup := third d key keysum g.valid g.free g.size data g.rights
  have eq : thirdHeader c l v a u = header .interpolant l v a s := by
    have early : before .interpolant s = s := rfl
    rw [header,countPtr,early,d.pc,BitVec.add_assoc];rfl
  exact ⟨⟨setup,eq,g.child⟩,g.outside,g.saved⟩

theorem third_same (c : Context) (l : Layout) (v : Input) (a : Values) (_same : stack u = stack w) :
    thirdHeader c l v a u = thirdHeader c l v a w := by
  rfl

structure InterpolantCombined (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : CPU) (front log : Events) (t : CPU) where
  site : Site c rom .interpolant l v a (thirdHeader c l v a u) u s
  frame : Frame site
  path : Path c s front (launch c .interpolant s)
  cost : front.length = steps .interpolant
  body : Child.Run site.child log t

theorem InterpolantPermit.pair (g : InterpolantPermit c rom l v a u s) (e : InterpolantPermit c rom l v a w t)
    (left : Integrate.Done c l v p a es u s) (right : Integrate.Done c l v p a es w t)
    (fst : s.reg 9 = l.settings) (fstsum : s.reg 26 = (Accumulator.area l v).base)
    (snd : t.reg 9 = l.settings) (sndsum : t.reg 26 = (Accumulator.area l v).base)
    (ok : Values.Valid v cs es ps a) (same : stack u = stack w)
    (one : Linear.Data .interpolant l v a s.mem) (two : Linear.Data .interpolant l v a t.mem) :
    ∃ front log m n, Nonempty (InterpolantCombined c rom l v a u s front log m) ∧
      Nonempty (InterpolantCombined c rom l v a w t front log n) := by
  obtain ⟨j,f⟩ := g.site left fst fstsum ok one
  have r := e.site right snd sndsum ok two
  have eq := third_same c l v a same
  rw [← eq] at r
  obtain ⟨i,h⟩ := r
  obtain ⟨xs,log,m,n,first,second,len,body,other⟩ := j.paired i ok same
  refine ⟨xs,log,m,n,⟨⟨j,f,first,len,body⟩⟩,?_⟩
  have pack : ∃ z, z = thirdHeader c l v a w ∧
      ∃ r : Site c rom .interpolant l v a z w t, Frame r ∧ Child.Run r.child log n :=
    ⟨_,eq,i,h,other⟩
  obtain ⟨_,rfl,r,frame,run⟩ := pack
  exact ⟨⟨r,frame,second,len,run⟩⟩

#print axioms InterpolantPermit.site
#print axioms third_same
#print axioms InterpolantPermit.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
