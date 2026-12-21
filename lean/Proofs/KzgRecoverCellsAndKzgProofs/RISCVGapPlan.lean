import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : CPU} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

structure Plan (c : Context) (l : Layout) (v : Input) (u : CPU) : Prop where
  prior : Scatter.Plan c l v u
  access : ∀ {history ys s}, Scatter.Run c l v u history (some ys) s →
    Installed c s ∧ Supply c l v u ys

inductive Run (c : Context) (l : Layout) (v : Input) (u : CPU) (history : Scatter.Record) :
    Option (List CosetEvals) → Log → CPU → Prop where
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

theorem Plan.paired (p : Plan c l v u) (q : Plan c l v w) (sp : u.reg 2 = w.reg 2)
    :
    ∃ history : Scatter.Record, ∃ res, ∃ xs : Log, ∃ s t,
      history.length + xs.length ≤ budget v ∧ Run c l v u history res xs s ∧ Run c l v w history res xs t := by
  obtain ⟨history,res,s,t,n,a,b⟩ := p.prior.paired q.prior sp
  cases res with
  | none =>
    exact ⟨history,none,[],s,t,Nat.add_le_add n (Nat.zero_le _),.exit a,.exit b⟩
  | some ys =>
    obtain ⟨ia,r⟩ := p.access a
    obtain ⟨ib,d⟩ := q.access b
    obtain ⟨xs,m,k,one,two,x,y,le⟩ := r.paired d sp (s := s) (t := t)
      ⟨a.tables,ia⟩ ⟨b.tables,ib⟩
    exact ⟨history,some ys,xs,m,k,Nat.add_le_add n le,.list a one x,.list b two y⟩

#print axioms Run.complete
#print axioms Run.rejected
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
