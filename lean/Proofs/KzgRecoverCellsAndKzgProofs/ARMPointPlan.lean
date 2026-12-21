import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointDone

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 980000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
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
  prior : Spectral.History
  setup : Log
  body : List Trace

def History.length (h : History) := h.prior.length + (h.setup.length + steps h.body)

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  prior : Spectral.Plan c l v u
  multiply : ∀ {hist ys s}, Spectral.Reach c l v u hist (some ys) s → Permit .times c l v u ys s

inductive Reach (c : Context) (l : Layout) (v : Input) (u : State) :
    History → Option (List CosetEvals) → State → Prop where
  | exit {hist s} (reject : Spectral.Reach c l v u hist none s) : Reach c l v u ⟨hist,[],[]⟩ none s
  | forward {hist ys xs s log t} (prior : Spectral.Reach c l v u hist (some ys) s)
      (run : Run .times c l v s xs log t)
      (result : Head .times c l v u ys 8192 t) :
      Reach c l v u ⟨hist,xs,log⟩ (some ys) t

variable {hist : History}

theorem Reach.complete (h : Reach c l v u hist (some ys) s) :
    Head .times c l v u ys 8192 s := by
  cases h with
  | forward _ _ result => exact result

theorem Reach.rejected (h : Reach c l v u hist none s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

def total (v : Input) := Spectral.total v + cost
attribute [local irreducible] Spectral.total cost

theorem Plan.paired (p : Plan c l v u) (q : Plan c l v w) (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ history : History, ∃ res s t,
      history.length ≤ total v ∧ Reach c l v u history res s ∧ Reach c l v w history res t := by
  obtain ⟨history,res,s,t,n,a,b⟩ := p.prior.paired q.prior sp link lu lw
  cases res with
  | none =>
    refine ⟨_,none,s,t,?_,.exit a,.exit b⟩
    simp only [History.length,List.length_nil,steps,List.map_nil,List.sum_nil,total]
    exact Nat.add_le_add n (Nat.zero_le _)
  | some ys =>
    have st : (stack u).body = (stack w).body := by simp only [stack,Stack.body,sp]
    obtain ⟨xs,es,j,f,one,two,h,g,len⟩ := (p.multiply a).paired (q.multiply b)
      (beginTimes a.complete) (beginTimes b.complete) st
    refine ⟨⟨history,xs,es⟩,some ys,j,f,?_,.forward a one h,.forward b two g⟩
    simp only [History.length,total]
    exact Nat.add_le_add n len

#print axioms Reach.complete
#print axioms Reach.rejected
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
