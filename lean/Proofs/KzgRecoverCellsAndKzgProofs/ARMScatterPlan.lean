import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterRoute

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

open Transform (Domain)

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  first : Transform.Plan c l v u
  rights : ∀ {history ys xs log s}, Domain c l v u history ys xs log s → Access c l v u ys s

structure Record where
  rows : Rows.History
  setup : Log
  roots : Log
  cells : Option Trace

def Record.length (r : Record) :=
  r.rows.length + r.setup.length + r.roots.length + (r.cells.map Trace.length).getD 0

inductive Run (c : Context) (l : Layout) (v : Input) (u : State) :
    Record → Option (List CosetEvals) → State → Prop where
  | exit {history t} (path : Rows.Validation c l v u history none t) :
      Run c l v u ⟨history,[],[],none⟩ none t
  | next {history ys xs log t trace z} (path : Domain c l v u history ys xs log t)
      (route : Route c l v u ys t trace z) : Run c l v u ⟨history,xs,log,some trace⟩ (some ys) z

variable {log : Record}

theorem Run.tables (h : Run c l v u log (some ys) s) : Tables c l v u ys s := by
  cases h with
  | next _ route => exact route.tables

theorem Run.rejected (h : Run c l v u log none s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

def total (v : Input) := Transform.budget v + budget v
attribute [local irreducible] Transform.budget budget

theorem Plan.paired (p : Plan c l v u) (q : Plan c l v w) (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ log : Record, ∃ res s t, log.length ≤ total v ∧ Run c l v u log res s ∧ Run c l v w log res t := by
  obtain ⟨history,res,xs,log,s,t,n,a,b⟩ := p.first.paired q.first sp link lu lw
  cases a with
  | stop check =>
    cases b with
    | stop other =>
      exact ⟨⟨history,[],[],none⟩,none,s,t,Nat.le_trans n (Nat.le_add_right _ (budget v)),.exit check,.exit other⟩
  | roots path =>
    cases b with
    | roots other =>
      obtain ⟨trace,m,k,le,⟨one⟩,⟨two⟩⟩ :=
        (p.rights path).paired (q.rights other) path.result other.result sp
      exact ⟨⟨history,xs,log,some trace⟩,_,m,k,Nat.add_le_add n le,.next path one,.next other two⟩

#print axioms Run.tables
#print axioms Run.rejected
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
