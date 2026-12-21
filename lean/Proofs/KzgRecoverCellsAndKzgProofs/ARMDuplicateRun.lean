import Proofs.KzgRecoverCellsAndKzgProofs.ARMDuplicateDone

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (firstBuffer workBuffer coeffBlock Both)
open Arena (VectorAt)
variable {b : Block} {y : Pipeline.Block}

attribute [local irreducible] setup

structure Run (b : Block) (c : Context) (l : Layout) (v : Input) (s : State) (xs log : Log) (t : State) : Prop where
  path : Path c s xs (setup b s)
  result : Result b c l v (setup b s) log t
  size : xs.length ≤ 5

def cost := 65541

theorem Run.bound (h : Run b c l v s xs log t) : xs.length + log.length ≤ cost := by
  rw [h.result.length]
  exact Nat.add_le_add h.size (Nat.le_refl _)

theorem Before.run (h : Before b c l v u ys y s) (k : Before b c l v w ys y t)
    (a : Rights b c l v s) (d : Rights b c l v t) (st : (stack u).body = (stack w).body) :
    ∃ xs log m n, Run b c l v s xs log m ∧ Run b c l v t xs log n ∧
      After b c l v u ys y m ∧ After b c l v w ys y n := by
  have left : Path c s (events b s) (setup b s) := by
    rw [setup];exact replay b s h.pc a.image a.grants
  have right : Path c t (events b t) (setup b t) := by
    rw [setup];exact replay b t k.pc d.image d.grants
  have eq := setup_trace b s t (h.pc.trans k.pc.symm) (h.sp.trans (st.trans k.sp.symm))
  rw [← eq] at right
  have len : (events b s).length ≤ 5 := by cases b <;> exact of_decide_eq_true rfl
  obtain ⟨log,m,n,one,two⟩ := h.paired k a d st
  exact ⟨_,_,_,_,⟨left,one,len⟩,⟨right,two,len⟩,h.finish (h.prepare a) one,k.finish (k.prepare d) two⟩

#print axioms Run.bound
#print axioms Before.run
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
