import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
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


structure Record where
  prior : Scatter.Record
  scan : Log
  initial : Log
  factors : Log

def Record.length (r : Record) := r.prior.length + r.scan.length + r.initial.length + r.factors.length

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  prior : Scan.Plan c l v u
  init : ∀ {hist ys xs s}, Scan.Run c l v u hist (some ys) xs s → AccessOne c l v s
  access : ∀ {hist ys xs s log r}, Scan.Run c l v u hist (some ys) xs s →
    Began c l v s log r → Head l v u ys 0 r → r.pc = c.base + 456#64 → Rights c l v u r ys

inductive Run (c : Context) (l : Layout) (v : Input) (u : State) :
    Record → Option (List CosetEvals) → State → Prop where
  | exit {hist xs s} (reject : Scan.Run c l v u hist none xs s) :
      Run c l v u ⟨hist,xs,[],[]⟩ none s
  | product {hist ys xs s log r tr t} (scan : Scan.Run c l v u hist (some ys) xs s)
      (start : Began c l v s log r) (result : End c l v u r ys tr t) :
      Run c l v u ⟨hist,xs,log,tr⟩ (some ys) t

variable {hist : Record}

theorem Run.complete (h : Run c l v u hist (some ys) s) :
    Head l v u ys (absent v).size s ∧ s.pc = c.base + 652#64 := by
  cases h with
  | product _ _ result => exact ⟨result.post,result.pc⟩

theorem Run.rejected (h : Run c l v u hist none s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

def total (v : Input) := Scan.budget v + 40 + ((absent v).size * budget + 8)

attribute [local irreducible] Scan.budget budget

theorem Plan.paired (p : Plan c l v u) (q : Plan c l v w) (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ history : Record, ∃ res s t,
      history.length ≤ total v ∧ Run c l v u history res s ∧ Run c l v w history res t := by
  obtain ⟨history,res,xs,s,t,n,a,b⟩ := p.prior.paired q.prior sp link lu lw
  cases res with
  | none =>
    refine ⟨_,none,s,t,?_,.exit a,.exit b⟩
    simp only [Record.length,List.length_nil,total]
    omega
  | some ys =>
    have st : (stack u).body = (stack w).body := by simp only [stack,Stack.body,sp]
    obtain ⟨log,j,f,h,k,len,left,right,pc,other⟩ := (p.init a).paired (q.init b) a.complete b.complete st
    obtain ⟨tr,m,d,end₁,end₂,lim⟩ := (p.access a h left pc).paired (q.access b k right other)
      st left right pc other
    exact ⟨_,some ys,m,d,Nat.add_le_add (Nat.add_le_add n len) lim,.product a h end₁,.product b k end₂⟩

#print axioms Run.complete
#print axioms Run.rejected
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
