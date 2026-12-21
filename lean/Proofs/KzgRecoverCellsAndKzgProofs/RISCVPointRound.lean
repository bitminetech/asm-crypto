import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointCopy

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

structure Trace where
  enter : Log
  body : Log
  prepare : Log
  copy : Log
  back : Log

def Trace.length (h : Trace) :=
  h.enter.length + h.body.length + h.prepare.length + h.copy.length + h.back.length

structure Supply (p : Stage) (c : Context) (l : Layout) (v : Input) (i : Nat) (s : CPU) where
  site : Products.Site p c s
  access : ∀ {xs log t}, Products.Ran site xs log t →
    Access p c .prepare t ∧ CopyAccess c (move p .prepare t)
  finish : ∀ {xs log t tr z}, Products.Ran site xs log t →
    Copy p c l v i (move p .prepare t) tr z → Access p c .next z

inductive Round (p : Stage) (c : Context) (l : Layout) (v : Input) (i : Nat) (s : CPU) :
    Trace → CPU → Prop where
  | run {a : Products.Site p c s} {xs log tr t z pre post}
      (call : Products.Ran a xs log t)
      (prepare : Path c t pre (move p .prepare t))
      (copy : Copy p c l v i (move p .prepare t) tr z)
      (back : Path c z post (move p .next z)) :
      Round p c l v i s ⟨xs,log,pre,tr,post⟩ (move p .next z)

def bound := 9 + Multiply.cost + 8 + 24 + 3

attribute [local irreducible] move Multiply.cost

theorem Supply.pair (a : Supply p c l v i s) (b : Supply p c l v i t)
    (h : Head p c l v u ys i s) (g : Head p c l v w ys i t) (hi : i < 8192)
    (top : (stack u).body = (stack w).body) :
    ∃ e : Trace, ∃ m n, Round p c l v i s e m ∧ Round p c l v i t e n ∧
      Head p c l v u ys (i+1) m ∧ Head p c l v w ys (i+1) n ∧ e.length ≤ bound := by
  obtain ⟨xs,log,r,z,one,two⟩ := a.site.pair b.site (h.bound.same g.bound top)
  have left := h.produced hi one
  have right := g.produced hi two
  obtain ⟨aa,ab⟩ := a.access one
  obtain ⟨ba,bb⟩ := b.access two
  obtain ⟨eq,tr,j,k,m,n⟩ := left.pair right hi top ab bb
  obtain ⟨f,fp⟩ := left.copied hi m
  obtain ⟨d,dp⟩ := right.copied hi n
  have first : Back p c j := ⟨a.finish one m,fp⟩
  have second : Back p c k := ⟨b.finish two n,dp⟩
  have same := first.paired second f d top
  have before := ba.path right.pc
  have after := second.path dp
  rw [← eq] at before
  rw [← same] at after
  refine ⟨_,_,_,.run one (aa.path left.pc) m (first.path fp),.run two before n after,
    first.next f hi,second.next d hi,?_⟩
  have len : tr.length = 24 := m.length
  have pre : (events p .prepare r).length = 8 := rfl
  have post : (events p .next j).length = 3 := rfl
  simp only [Trace.length,bound,pre,post,len]
  have := one.bound
  omega

#print axioms Supply.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
