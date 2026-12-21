import Proofs.KzgRecoverCellsAndKzgProofs.ARMDuplicateRun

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

structure History where
  prior : Stride.Record
  setup : Log
  body : Log

def History.length (h : History) := h.prior.length + (h.setup.length + h.body.length)

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  prior : Stride.Plan c l v u
  copy : ∀ {hist ys s}, Stride.Run c l v u hist (some ys) s → Rights .forward c l v s

inductive Reach (c : Context) (l : Layout) (v : Input) (u : State) :
    History → Option (List CosetEvals) → State → Prop where
  | exit {hist s} (reject : Stride.Run c l v u hist none s) : Reach c l v u ⟨hist,[],[]⟩ none s
  | forward {hist ys xs s log t} (prior : Stride.Run c l v u hist (some ys) s)
      (run : Run .forward c l v s xs log t)
      (result : After .forward c l v u ys (Arena.permuted v ys.toArray) t) :
      Reach c l v u ⟨hist,xs,log⟩ (some ys) t

variable {hist : History}

theorem Reach.complete (h : Reach c l v u hist (some ys) s) :
    After .forward c l v u ys (Arena.permuted v ys.toArray) s := by
  cases h with
  | forward _ _ result => exact result

theorem Reach.rejected (h : Reach c l v u hist none s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

def total (v : Input) := Stride.total v + cost
attribute [local irreducible] Stride.total cost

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
    obtain ⟨xs,log,j,f,one,two,left,right⟩ := (beginForward a.complete).run
      (beginForward b.complete) (p.copy a) (q.copy b) st
    refine ⟨_,some ys,j,f,?_,.forward a one left,.forward b two right⟩
    simp only [History.length,total]
    exact Nat.add_le_add n one.bound

#print axioms Reach.complete
#print axioms Reach.rejected
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
