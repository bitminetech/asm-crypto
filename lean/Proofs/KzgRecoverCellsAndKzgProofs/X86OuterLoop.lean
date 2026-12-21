import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterRound

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


attribute [local irreducible] key polynomial run budget Descending.cost

structure End (c : Context) (l : Layout) (v : Input) (u r : Cpu) (ys : List CosetEvals)
    (xs : Log) (s : Cpu) : Prop where
  trail : Trail c l v u r ys .lookup (absent v).size xs s
  post : Head l v u ys (absent v).size s
  pc : s.rip = c.base + 781#64

theorem loop {i : Nat} {xs : Log} {s t : Cpu}
    (a : Rights c l v u r ys) (b : Rights c l v w z ys)
    (st : (stack u).body = (stack w).body) (le : i ≤ (absent v).size)
    (h : Cursor c l v u r ys i xs s) (k : Cursor c l v w z ys i xs t) :
    ∃ log : Log, ∃ m n, End c l v u r ys log m ∧ End c l v w z ys log n ∧
      log.length ≤ xs.length + ((absent v).size - i) * budget + 8 := by
  obtain ⟨ts,p,q,lim,left,right⟩ := (a.test h.trail h.post h.pc le).paired
    (b.test k.trail k.post k.pc le) h.post k.post le st
  have one := h.trail.test p
  have two := k.trail.test q
  by_cases hi : i < (absent v).size
  · obtain ⟨ps,j,f,f₁,f₂,len₁⟩ := pick a b st hi one two left right
    obtain ⟨ds,m,n,g₁,g₂,len₂⟩ := prepare a b st f₁ f₂
    obtain ⟨rs,p',q',h₁,h₂,len₃⟩ := round a b st g₁ g₂
    obtain ⟨log,e,d,end₁,end₂,len₄⟩ := loop (i := i+1) a b st hi h₁ h₂
    refine ⟨log,e,d,end₁,end₂,?_⟩
    rw [show (absent v).size - i = ((absent v).size - (i+1)) + 1 by omega,Nat.succ_mul]
    rw [List.length_append] at len₁
    have cost : budget = 146 + Descending.cost 64 := by unfold budget;rfl
    omega
  · have eq : i = (absent v).size := by omega
    subst i
    refine ⟨_,_,_,⟨one,left.toHead,by simpa using left.pc⟩,
      ⟨two,right.toHead,by simpa using right.pc⟩,?_⟩
    rw [List.length_append,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    omega
termination_by (absent v).size - i
decreasing_by omega

theorem Rights.paired (a : Rights c l v u r ys) (b : Rights c l v w z ys)
    (st : (stack u).body = (stack w).body) (p : Head l v u ys 0 r) (q : Head l v w ys 0 z)
    (pc : r.rip = c.base + 482#64) (other : z.rip = c.base + 482#64) :
    ∃ log : Log, ∃ m n, End c l v u r ys log m ∧ End c l v w z ys log n ∧
      log.length ≤ (absent v).size * budget + 8 := by
  simpa only [List.length_nil,Nat.zero_add,Nat.sub_zero] using
    loop (i := 0) a b st (Nat.zero_le _) ⟨.start,p,pc⟩ ⟨.start,q,other⟩

#print axioms loop
#print axioms Rights.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
