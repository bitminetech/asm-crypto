import Proofs.KzgRecoverCellsAndKzgProofs.X86PointRound

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

inductive Trail (p : Stage) (c : Context) (l : Layout) (v : Input) (r : Cpu) :
    Nat → List Trace → Cpu → Prop where
  | start : Trail p c l v r 0 [] r
  | step {i es s e t} (before : Trail p c l v r i es s) (now : Round p c l v i s e t) :
      Trail p c l v r (i+1) (es ++ [e]) t

def Rights (p : Stage) (c : Context) (l : Layout) (v : Input) (u : Cpu)
    (ys : List CosetEvals) (r : Cpu) :=
  ∀ {i es s}, Trail p c l v r i es s → Head p c l v u ys i s → i < 8192 → Nonempty (Supply p c l v i s)

def steps (es : List Trace) := (es.map Trace.length).sum

theorem steps_add (es : List Trace) (e : Trace) :
    steps (es ++ [e]) = steps es + e.length := by simp [steps]

attribute [local irreducible] bound steps

theorem loop {i : Nat} {es : List Trace} {s t : Cpu}
    (a : Rights p c l v u ys r) (b : Rights p c l v w ys z)
    (st : (stack u).body = (stack w).body) (le : i ≤ 8192)
    (one : Trail p c l v r i es s) (two : Trail p c l v z i es t)
    (h : Head p c l v u ys i s) (g : Head p c l v w ys i t) :
    ∃ log m n, Trail p c l v r 8192 log m ∧ Trail p c l v z 8192 log n ∧
      Head p c l v u ys 8192 m ∧ Head p c l v w ys 8192 n ∧
      steps log ≤ steps es + (8192 - i) * bound := by
  by_cases hi : i < 8192
  · obtain ⟨f⟩ := a one h hi
    obtain ⟨d⟩ := b two g hi
    obtain ⟨e,j,k,left,right,hh,gg,n⟩ := f.pair d h g hi st
    obtain ⟨log,m,t',p',q',x,y,len⟩ := loop (i := i+1) a b st hi
      (one.step left) (two.step right) hh gg
    rw [steps_add] at len
    have lim : 8192 - i = (8192 - (i+1))+1 := by omega
    refine ⟨_,_,_,p',q',x,y,?_⟩
    rw [lim,Nat.add_mul,Nat.one_mul]
    omega
  · have eq : i = 8192 := by omega
    subst i
    exact ⟨_,_,_,one,two,h,g,Nat.le_add_right _ _⟩
termination_by 8192 - i
decreasing_by omega

theorem Rights.paired (a : Rights p c l v u ys r) (b : Rights p c l v w ys z)
    (st : (stack u).body = (stack w).body)
    (h : Head p c l v u ys 0 r) (g : Head p c l v w ys 0 z) :
    ∃ log m n, Trail p c l v r 8192 log m ∧ Trail p c l v z 8192 log n ∧
      Head p c l v u ys 8192 m ∧ Head p c l v w ys 8192 n ∧ steps log ≤ 8192 * bound := by
  obtain ⟨log,m,n,f,d,hh,gg,lim⟩ := loop a b st (Nat.zero_le _) .start .start h g
  rw [show steps [] = 0 by unfold steps; rfl,Nat.zero_add] at lim
  exact ⟨_,_,_,f,d,hh,gg,lim⟩

#print axioms steps_add
#print axioms loop
#print axioms Rights.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
