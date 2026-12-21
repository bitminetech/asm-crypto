import Proofs.KzgRecoverCellsAndKzgProofs.ARMCosetFirst

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.SecondCopy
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


structure History where
  prior : FirstCoset.History
  xs : Log
  log : Log

def History.length (h : History) := h.prior.length + (h.xs.length + h.log.length)

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  prior : FirstCoset.Plan c l v u
  access : ∀ {hist ys s}, FirstCoset.Reach c l v u hist (some ys) s → Duplicate.Rights .shifted c l v s

inductive Reach (c : Context) (l : Layout) (v : Input) (u : State) :
    History → Option (List CosetEvals) → State → Prop where
  | exit {hist s} (reject : FirstCoset.Reach c l v u hist none s) :
      Reach c l v u ⟨hist,[],[]⟩ none s
  | step {hist ys s xs log t} (prior : FirstCoset.Reach c l v u hist (some ys) s)
      (run : Duplicate.Run .shifted c l v s xs log t)
      (result : CosetPhase.Denominator c l v u ys t) :
      Reach c l v u ⟨hist,xs,log⟩ (some ys) t

variable {hist : History}

theorem Reach.complete (h : Reach c l v u hist (some ys) s) :
    CosetPhase.Denominator c l v u ys s := by
  cases h with
  | step => assumption

theorem Reach.rejected (h : Reach c l v u hist none s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

def cost := Duplicate.cost
def total (v : Input) := FirstCoset.total v + cost
attribute [local irreducible] FirstCoset.total

theorem Plan.paired (p : Plan c l v u) (q : Plan c l v w) (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ history : History, ∃ res s t,
      history.length ≤ total v ∧ Reach c l v u history res s ∧ Reach c l v w history res t := by
  obtain ⟨history,res,s,t,n,a,b⟩ := p.prior.paired q.prior sp link lu lw
  cases res with
  | none =>
    refine ⟨_,none,s,t,?_,.exit a,.exit b⟩
    simp only [History.length,List.length_nil,total]
    exact Nat.add_le_add n (Nat.zero_le _)
  | some ys =>
    have st : (stack u).body = (stack w).body := by simp only [stack,Stack.body,sp]
    obtain ⟨xs,log,j,f,one,two,g,h⟩ :=
      a.complete.toBefore.run b.complete.toBefore (p.access a) (q.access b) st
    refine ⟨_,some ys,j,f,?_,.step a one (CosetPhase.afterCopy a.complete one g),
      .step b two (CosetPhase.afterCopy b.complete two h)⟩
    simp only [History.length,total]
    exact Nat.add_le_add n (one.bound)

#print axioms Reach.complete
#print axioms Reach.rejected
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.SecondCopy
