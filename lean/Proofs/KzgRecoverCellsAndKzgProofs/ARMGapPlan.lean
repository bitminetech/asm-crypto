import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  prior : Scatter.Plan c l v u
  access : ∀ {history ys s}, Scatter.Run c l v u history (some ys) s →
    Installed c s ∧ Mapped u.mem s.mem ∧ Supply c l v u ys

inductive Run (c : Context) (l : Layout) (v : Input) (u : State) (history : Scatter.Record) :
    Option (List CosetEvals) → Log → State → Prop where
  | exit {s} (reject : Scatter.Run c l v u history none s) : Run c l v u history none [] s
  | list {s ys xs t} (before : Scatter.Run c l v u history (some ys) s)
      (path : Path c s xs t) (result : End c l v u ys t) : Run c l v u history (some ys) xs t

variable {history : Scatter.Record}

theorem Run.complete (h : Run c l v u history (some ys) xs s) : End c l v u ys s := by
  cases h with
  | list _ _ result => exact result

theorem Run.rejected (h : Run c l v u history none xs s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

def budget (v : Input) := Scatter.total v + (4 + 128 * cost v)

attribute [local irreducible] Scatter.total cost

theorem Plan.paired (p : Plan c l v u) (q : Plan c l v w) (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ history : Scatter.Record, ∃ res, ∃ xs : Log, ∃ s t,
      history.length + xs.length ≤ budget v ∧ Run c l v u history res xs s ∧ Run c l v w history res xs t := by
  obtain ⟨history,res,s,t,n,a,b⟩ := p.prior.paired q.prior sp link lu lw
  cases res with
  | none =>
    exact ⟨history,none,[],s,t,Nat.add_le_add n (Nat.zero_le _),.exit a,.exit b⟩
  | some ys =>
    obtain ⟨ia,ma,r⟩ := p.access a
    obtain ⟨ib,mb,d⟩ := q.access b
    obtain ⟨xs,m,k,one,two,x,y,le⟩ := r.paired d sp (s := s) (t := t)
      ⟨a.tables,ia,ma⟩ ⟨b.tables,ib,mb⟩
    exact ⟨history,some ys,xs,m,k,Nat.add_le_add n le,.list a one x,.list b two y⟩

#print axioms Run.complete
#print axioms Run.rejected
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
