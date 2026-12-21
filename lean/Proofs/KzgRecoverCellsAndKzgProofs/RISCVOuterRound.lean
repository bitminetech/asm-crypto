import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterPrepare

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


attribute [local irreducible] polynomial key run Vanishing.root

structure Cursor (c : Context) (l : Layout) (v : Input) (u r : CPU) (ys : List CosetEvals)
    (i : Nat) (xs : Log) (s : CPU) : Prop where
  trail : Trail c l v u r ys .test i xs s
  post : Head l v u ys i s
  pc : s.pc = c.base + 424#64

def budget := 146 + Descending.cost 64

theorem allowance (hi : i ≤ 64) : Descending.cost i ≤ Descending.cost 64 :=
  by unfold Descending.cost;exact Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.le_refl _)

theorem round (a : Rights c l v u r ys) (b : Rights c l v w z ys)
    (st : (stack u).body = (stack w).body) {hi : i < (absent v).size}
    (h : Prepared c l v u r ys i hi xs s) (k : Prepared c l v w z ys i hi xs t) :
    ∃ log : Log, ∃ m n, Cursor c l v u r ys (i+1) log m ∧ Cursor c l v w z ys (i+1) log n ∧
      log.length ≤ xs.length + (Descending.cost 64 + 8) := by
  obtain ⟨ls,j,f,left,right,lim⟩ := (a.descend h.trail hi).paired (b.descend k.trail hi)
    st h.current k.current h.pc k.pc
  obtain ⟨p,d⟩ := complete h.post left
  obtain ⟨q,e⟩ := complete k.post right
  have l := h.trail.descend left
  have g := k.trail.descend right
  have one := a.advance l left.pc
  have two := b.advance g right.pc
  have first := one.path left.pc
  have second := two.path right.pc
  have eq := advance_trace p q (left.pc.trans right.pc.symm) (p.sp.trans (st.trans q.sp.symm))
  rw [← eq] at second
  obtain ⟨next,pc⟩ := one.next p hi d
  obtain ⟨next',pc'⟩ := two.next q hi e
  refine ⟨_,_,_,⟨l.advance first,next,pc⟩,⟨g.advance second,next',pc'⟩,?_⟩
  rw [List.length_append,List.length_append,Nat.add_assoc]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (lim.trans (allowance
    (hi.le.trans (Short.absent_size h.post.data.table.room.ready)))) (length .advance j))

#print axioms allowance
#print axioms round
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
