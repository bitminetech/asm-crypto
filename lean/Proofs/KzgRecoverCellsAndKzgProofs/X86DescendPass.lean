import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendTrail

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)
open Crypto.X86_64 (byteView)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : Cpu} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

open FactorCall
attribute [local irreducible] move

structure Head (c : Context) (l : Layout) (v : Input) (u r : Cpu) (p : Array Fr) (x : Fr)
    (i : Nat) (xs : Log) (s : Cpu) : Prop where
  trail : Trail c l v u r xs s
  data : Current l v u p x i s
  pc : s.rip = c.base + 644#64

structure Mid (c : Context) (l : Layout) (v : Input) (u r : Cpu) (p : Array Fr) (x : Fr)
    (i : Nat) (xs : Log) (s : Cpu) : Prop where
  trail : Trail c l v u r xs s
  data : Scaled l v u p x i s
  pc : s.rip = c.base + (if i = 0 then 751#64 else 688#64)

structure End (c : Context) (l : Layout) (v : Input) (u r : Cpu) (p : Array Fr) (x : Fr)
    (xs : Log) (s : Cpu) : Prop where
  trail : Trail c l v u r xs s
  data : Holds l v (product p x) (byteView s.mem)
  bound : Bound l v u s 0
  pc : s.rip = c.base + 770#64

def firstCost := 2 + (6 + Multiply.cost)

theorem scale (a : Rights c l v u r p x) (b : Rights c l v w z p x)
    (st : (stack u).body = (stack w).body)
    (h : Head c l v u r p x i xs s) (k : Head c l v w z p x i xs t) :
    ∃ log : Log, ∃ m n, Mid c l v u r p x i log m ∧ Mid c l v w z p x i log n ∧
      log.length ≤ xs.length + firstCost := by
  have f := a.test h.trail h.data h.pc
  have g := b.test k.trail k.data k.pc
  obtain ⟨trace,hs,ht,count⟩ := f.pair g h.data.toBound k.data.toBound st
  have left := h.trail.test f h.data.toBound (h.data.index_lt.le.trans h.data.size) hs
  have right := k.trail.test g k.data.toBound (k.data.index_lt.le.trans k.data.size) ht
  obtain ⟨ls,lp⟩ := f.enter h.data
  obtain ⟨rs,rp⟩ := g.enter k.data
  obtain ⟨j⟩ := a.mul left ls lp
  obtain ⟨q⟩ := b.mul right rs rp
  obtain ⟨setup,body,m,n,one,two⟩ := j.pair q (ls.toBound.same rs.toBound st)
  obtain ⟨lh,lf⟩ := one.scale ls (of_decide_eq_true ·)
  obtain ⟨rh,rf⟩ := two.scale rs (of_decide_eq_true ·)
  refine ⟨_,m,n,⟨left.multiply one lf,lh,?_⟩,⟨right.multiply two rf,rh,?_⟩,?_⟩
  · simpa only [decide_eq_true_eq] using one.back.1
  · simpa only [decide_eq_true_eq] using two.back.1
  · rw [List.length_append,List.length_append,List.length_append]
    have bound := one.bound
    unfold firstCost
    omega

#print axioms scale
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
