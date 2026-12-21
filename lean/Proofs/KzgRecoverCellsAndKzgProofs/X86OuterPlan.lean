import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterStart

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


structure Record where
  prior : Scatter.Record
  scan : Log
  initial : Log
  factors : Log

def Record.length (r : Record) := r.prior.length + r.scan.length + r.initial.length + r.factors.length

structure Plan (c : Context) (l : Layout) (v : Input) (u : Cpu) : Prop where
  prior : Scan.Plan c l v u
  init : ∀ {hist ys xs s}, Scan.Run c l v u hist (some ys) xs s → AccessOne c l v s
  access : ∀ {hist ys xs s log r}, Scan.Run c l v u hist (some ys) xs s →
    Began c l v s log r → Head l v u ys 0 r → r.rip = c.base + 482#64 → Rights c l v u r ys

inductive Run (c : Context) (l : Layout) (v : Input) (u : Cpu) :
    Record → Option (List CosetEvals) → Cpu → Prop where
  | exit {hist xs s} (reject : Scan.Run c l v u hist none xs s) :
      Run c l v u ⟨hist,xs,[],[]⟩ none s
  | product {hist ys xs s log r tr t} (scan : Scan.Run c l v u hist (some ys) xs s)
      (start : Began c l v s log r) (result : End c l v u r ys tr t) :
      Run c l v u ⟨hist,xs,log,tr⟩ (some ys) t

variable {hist : Record}

theorem Run.complete (h : Run c l v u hist (some ys) s) :
    Head l v u ys (absent v).size s ∧ s.rip = c.base + 781#64 := by
  cases h with
  | product _ _ result => exact ⟨result.post,result.pc⟩

theorem Run.rejected (h : Run c l v u hist none s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

def total (v : Input) := Scan.budget v + 40 + ((absent v).size * budget + 8)

attribute [local irreducible] Scan.budget budget

theorem Plan.paired (p : Plan c l v u) (q : Plan c l v w) (sp : u.regs.get .rsp = w.regs.get .rsp) :
    ∃ history : Record, ∃ res s t,
      history.length ≤ total v ∧ Run c l v u history res s ∧ Run c l v w history res t := by
  obtain ⟨history,res,xs,s,t,n,a,b⟩ := p.prior.paired q.prior sp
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
