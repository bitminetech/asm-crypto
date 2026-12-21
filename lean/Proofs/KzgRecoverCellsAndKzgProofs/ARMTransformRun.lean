import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Path Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (Impact area)
open Rows (Held Slots Validated)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Phase}
  {ys : List CosetEvals} {xs log : Log} {j : First p c s} {k : Second c s}

attribute [local irreducible] args launch

structure Rooted (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (t : State) : Prop extends Parsed l v u ys t where
  pc : t.pc = c.base + 240#64
  roots : RootsOfUnity.Prefix t.mem (area l v .roots).base 8192 8192

structure Domain (c : Context) (l : Layout) (v : Input) (u : State)
    (history : Rows.History) (ys : List CosetEvals) (xs log : Log) (t : State) where
  before : State
  checked : Rows.Validation c l v u history (some ys) before
  first : First .full c before
  execution : Natural first xs log t

variable {history : Rows.History}

theorem Domain.result (h : Domain c l v u history ys xs log t) : Rooted c l v u ys t :=
  ⟨h.execution.parsed (start h.checked.valid),h.execution.back.1,
    h.execution.table h.checked.valid.state.toHeld⟩

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  validation : Rows.Plan c l v u
  resources : ∀ {history ys s}, Rows.Validation c l v u history (some ys) s →
    Nonempty (First .full c s)

inductive Stage (c : Context) (l : Layout) (v : Input) (u : State) (history : Rows.History) :
    Option (List CosetEvals) → Log → Log → State → Prop where
  | stop {t} (exit : Rows.Validation c l v u history none t) :
      Stage c l v u history none [] [] t
  | roots {ys xs log t} (domain : Domain c l v u history ys xs log t) :
      Stage c l v u history (some ys) xs log t

def budget (v : Input) := Rows.budget v + 7 + rootBound 8192

attribute [local irreducible] rootBound Rows.budget

theorem Plan.paired (a : Plan c l v u) (b : Plan c l v w)
    (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ history : Rows.History, ∃ res, ∃ xs log : Log, ∃ t z,
      history.length + xs.length + log.length ≤ budget v ∧
      Stage c l v u history res xs log t ∧ Stage c l v w history res xs log z := by
  obtain ⟨history,res,s,r,len,left,right⟩ := a.validation.paired b.validation sp link lu lw
  cases res with
  | none =>
    exact ⟨history,none,[],[],s,r,by simp only [budget,List.length_nil]; omega,.stop left,.stop right⟩
  | some ys =>
    obtain ⟨one⟩ := a.resources left
    obtain ⟨two⟩ := b.resources right
    have p := left.valid.state.toHeld
    have q := right.valid.state.toHeld
    obtain ⟨xs,log,t,z,h,g⟩ := one.pair two (p.stackEq q sp) (p.bindings.work.trans q.bindings.work.symm)
    have bound : log.length ≤ rootBound 8192 := h.bound
    have n := h.count
    exact ⟨history,some ys,xs,log,t,z,by unfold budget; omega,
      .roots ⟨s,left,one,h⟩,.roots ⟨r,right,two,g⟩⟩

#print axioms Domain.result
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
