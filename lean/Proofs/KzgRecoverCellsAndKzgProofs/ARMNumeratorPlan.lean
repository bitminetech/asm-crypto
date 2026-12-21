import Proofs.KzgRecoverCellsAndKzgProofs.ARMNumerator

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Numerator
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

open Spectral (Plain Pass)

structure History where
  prior : PointLoop.History
  setup : Log
  body : Log

def History.length (h : History) := h.prior.length + (h.setup.length + h.body.length)

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  prior : PointLoop.Plan c l v u
  fft : ∀ {hist ys s}, PointLoop.Reach c l v u hist (some ys) s → Nonempty (Plain .numerator c s)

inductive Reach (c : Context) (l : Layout) (v : Input) (u : State) :
    History → Option (List CosetEvals) → State → Prop where
  | exit {hist s} (reject : PointLoop.Reach c l v u hist none s) : Reach c l v u ⟨hist,[],[]⟩ none s
  | numerator {hist ys xs s log t} (prior : PointLoop.Reach c l v u hist (some ys) s)
      (a : Plain .numerator c s) (run : Pass a xs log t)
      (result : Shift c l v u ys t) :
      Reach c l v u ⟨hist,xs,log⟩ (some ys) t

variable {hist : History}

theorem Reach.complete (h : Reach c l v u hist (some ys) s) :
    Shift c l v u ys s := by
  cases h with
  | numerator _ _ _ result => exact result

theorem Reach.rejected (h : Reach c l v u hist none s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

def cost := 9 + Crypto.Kzg.Fft.ARM64.instructionBound 13

def total (v : Input) := PointLoop.total v + cost
attribute [local irreducible] PointLoop.total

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
    obtain ⟨left⟩ := p.fft a
    obtain ⟨right⟩ := q.fft b
    have top := a.complete.sp.trans (st.trans b.complete.sp.symm)
    obtain ⟨xs,log,j,f,one,two⟩ := left.pair right a.complete.next b.complete.next top
    refine ⟨_,some ys,j,f,?_,.numerator a left one (evaluated a.complete one),
      .numerator b right two (evaluated b.complete two)⟩
    simp only [History.length,total]
    exact Nat.add_le_add n (Nat.add_le_add one.count one.cost)

#print axioms Reach.complete
#print axioms Reach.rejected
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Numerator
