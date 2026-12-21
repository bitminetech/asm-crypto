import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendRound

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

attribute [local irreducible] firstCost constantCost stepCost

def cost (i : Nat) := i * (firstCost + stepCost) + (firstCost + constantCost)

theorem loop (a : Rights c l v u r p x) (b : Rights c l v w z p x)
    (st : (stack u).body = (stack w).body)
    (h : Head c l v u r p x i xs s) (k : Head c l v w z p x i xs t) :
    ∃ log : Log, ∃ m n, End c l v u r p x log m ∧ End c l v w z p x log n ∧
      log.length ≤ xs.length + cost i := by
  induction i generalizing xs s t with
  | zero =>
    obtain ⟨_,_,_,l,r,len⟩ := scale a b st h k
    obtain ⟨log,m,n,f,g,count⟩ := finish a b st l r
    refine ⟨log,m,n,f,g,?_⟩
    rw [cost,Nat.zero_mul]
    omega
  | succ i ih =>
    obtain ⟨_,_,_,l,r,len⟩ := scale a b st h k
    obtain ⟨_,_,_,f,g,count⟩ := repeatStep a b st l r
    obtain ⟨log,m,n,left,right,limit⟩ := ih f g
    refine ⟨log,m,n,left,right,?_⟩
    rw [cost,Nat.succ_mul]
    unfold cost at limit
    omega

theorem Rights.paired (a : Rights c l v u r p x) (b : Rights c l v w z p x)
    (st : (stack u).body = (stack w).body)
    (h : Current l v u p x i r) (k : Current l v w p x i z)
    (pc : r.rip = c.base + 644#64) (other : z.rip = c.base + 644#64) :
    ∃ log : Log, ∃ m n, End c l v u r p x log m ∧ End c l v w z p x log n ∧
      log.length ≤ cost i := by
  obtain ⟨log,m,n,f,g,lim⟩ := loop a b st ⟨.start,h,pc⟩ ⟨.start,k,other⟩
  exact ⟨log,m,n,f,g,by simpa only [List.length_nil,Nat.zero_add] using lim⟩

#print axioms loop
#print axioms Rights.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
