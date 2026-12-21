import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterTrail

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


attribute [local irreducible] polynomial key run

structure Carry (c : Context) (l : Layout) (v : Input) (u r : CPU) (ys : List CosetEvals)
    (i : Nat) (hi : i < (absent v).size) (xs : Log) (s : CPU) : Prop where
  trail : Trail c l v u r ys .lead i xs s
  post : Loaded l v u ys i hi s
  pc : s.pc = c.base + 504#64

theorem pick (a : Rights c l v u r ys) (b : Rights c l v w z ys)
    (_st : (stack u).body = (stack w).body) (hi : i < (absent v).size)
    (h : Trail c l v u r ys .lookup i xs s) (k : Trail c l v w z ys .lookup i xs t)
    (p : Tested c l v u ys i s) (q : Tested c l v w ys i t) :
    ∃ log : Log, ∃ m n, Carry c l v u r ys i hi log m ∧ Carry c l v w z ys i hi log n ∧
      log.length ≤ xs.length + 90 := by
  obtain ⟨ls,rs,j,f,y,g⟩ := p.paired q (a.lookup h p hi) (b.lookup k q hi) hi
  have l := h.lookup y
  have d := k.lookup g
  have eq := select_trace j f (y.reverse.pc.trans g.reverse.pc.symm)
  have lhs := (a.select l).path y.reverse.pc
  have rhs := (b.select d).path g.reverse.pc
  rw [← eq] at rhs
  have left := l.select lhs
  have right := d.select rhs
  obtain ⟨one,old,src⟩ := y.select
  obtain ⟨two,new,other⟩ := g.select
  obtain ⟨zs,m,n,copy,copy'⟩ := src.pair other (a.root left) (b.root right)
  obtain ⟨next,pc⟩ := one.read old copy
  obtain ⟨next',pc'⟩ := two.read new copy'
  refine ⟨_,m,n,⟨left.root copy,next,pc⟩,⟨right.root copy',next',pc'⟩,?_⟩
  simp only [List.length_append,copy.length]
  have := y.bound
  have lim := length .select j
  omega

#print axioms pick
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
