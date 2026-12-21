import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendPass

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
attribute [local irreducible] move firstCost

def constantCost := 6 + 64
def stepCost := 6 + Subtract.cost + 2

theorem finish (a : Rights c l v u r p x) (b : Rights c l v w z p x)
    (st : (stack u).body = (stack w).body)
    (h : Mid c l v u r p x 0 xs s) (k : Mid c l v w z p x 0 xs t) :
    ∃ log : Log, ∃ m n, End c l v u r p x log m ∧ End c l v w z p x log n ∧
      log.length ≤ xs.length + constantCost := by
  obtain ⟨j⟩ := a.neg h.trail h.data h.pc
  obtain ⟨q⟩ := b.neg k.trail k.data k.pc
  obtain ⟨setup,body,m,n,one,two⟩ := j.pair q (h.data.toBound.same k.data.toBound st)
  obtain ⟨lh,lb,lf⟩ := one.finish h.data
  obtain ⟨rh,rb,rf⟩ := two.finish k.data
  refine ⟨_,m,n,⟨h.trail.negate one lf,lh,lb,one.back.1⟩,
    ⟨k.trail.negate two rf,rh,rb,two.back.1⟩,?_⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add_left one.bound _

theorem repeatStep (a : Rights c l v u r p x) (b : Rights c l v w z p x)
    (st : (stack u).body = (stack w).body)
    (h : Mid c l v u r p x (i+1) xs s) (k : Mid c l v w z p x (i+1) xs t) :
    ∃ log : Log, ∃ m n, Head c l v u r p x i log m ∧ Head c l v w z p x i log n ∧
      log.length ≤ xs.length + stepCost := by
  have pos : 0 < i+1 := Nat.succ_pos _
  obtain ⟨j⟩ := a.sub h.trail h.data pos h.pc
  obtain ⟨q⟩ := b.sub k.trail k.data pos k.pc
  obtain ⟨setup,body,m,n,one,two⟩ := j.pair q (h.data.toBound.same k.data.toBound st)
  obtain ⟨ld,lr,lb,lf⟩ := one.descend h.data pos
  obtain ⟨rd,rr,rb,rf⟩ := two.descend k.data pos
  have left := h.trail.subtract one lf
  have right := k.trail.subtract two rf
  have f := a.back left lb pos one.back.1
  have g := b.back right rb pos two.back.1
  obtain ⟨trace,hs,ht,count⟩ := f.pair g lb rb st
  obtain ⟨ls,lp⟩ := f.reenter lb pos h.data.index_lt h.data.size ld lr
  obtain ⟨rs,rp⟩ := g.reenter rb pos k.data.index_lt k.data.size rd rr
  refine ⟨_,_,_,⟨left.back f lb pos hs,ls,lp⟩,⟨right.back g rb pos ht,rs,rp⟩,?_⟩
  rw [List.length_append,List.length_append,List.length_append]
  have bound := one.bound
  unfold stepCost
  omega

#print axioms finish
#print axioms repeatStep
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
