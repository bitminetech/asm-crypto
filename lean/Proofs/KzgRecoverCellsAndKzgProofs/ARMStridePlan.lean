import Proofs.KzgRecoverCellsAndKzgProofs.ARMStrideLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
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

open Short (full sparse target)
open Arena (VectorAt)

structure Record where
  prior : Factors.Record
  init : Log
  wipe : Log
  stride : Log

def Record.length (r : Record) := r.prior.length + (r.init.length + r.wipe.length) + r.stride.length

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  prior : Factors.Plan c l v u
  clear : ∀ {hist ys s}, Factors.Run c l v u hist (some ys) s →
    Clear.Rights .coefficients c (Z l v) s
  access : ∀ {hist ys s xs log r}, Factors.Run c l v u hist (some ys) s →
    Clear.Run .coefficients c (Z l v) s xs log r → Empty c l v u ys r → Rights c l v u ys r

inductive Run (c : Context) (l : Layout) (v : Input) (u : State) :
    Record → Option (List CosetEvals) → State → Prop where
  | exit {hist s} (reject : Factors.Run c l v u hist none s) :
      Run c l v u ⟨hist,[],[],[]⟩ none s
  | placed {hist ys xs s log r tr t} (before : Factors.Run c l v u hist (some ys) s)
      (wipe : Clear.Run .coefficients c (Z l v) s xs log r)
      (stride : Path c r tr t) (result : End c l v u ys t) :
      Run c l v u ⟨hist,xs,log,tr⟩ (some ys) t

variable {hist : Record}

theorem Run.complete (h : Run c l v u hist (some ys) s) : End c l v u ys s := by
  cases h with
  | placed _ _ _ result => exact result

theorem Run.rejected (h : Run c l v u hist none s) : Rows.Rejected l v u s := by
  cases h with
  | exit path => exact path.rejected

theorem End.coefficients (h : End c l v u ys s) :
    ∃ block : Pipeline.Block, block.toArray = Pipeline.zeroCoeff v ∧
      VectorAt l v .coefficients s.mem block :=
  ⟨_,Short.sparseDone v,h.values⟩

def total (v : Input) := Factors.total v + 49155 + 2742

attribute [local irreducible] Factors.total

theorem Plan.paired (p : Plan c l v u) (q : Plan c l v w) (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ history : Record, ∃ res s t,
      history.length ≤ total v ∧ Run c l v u history res s ∧ Run c l v w history res t := by
  obtain ⟨history,res,s,t,n,a,b⟩ := p.prior.paired q.prior sp link lu lw
  cases res with
  | none =>
    refine ⟨_,none,s,t,?_,.exit a,.exit b⟩
    simp only [Record.length,List.length_nil,total]
    omega
  | some ys =>
    have st : (stack u).body = (stack w).body := by simp only [stack,Stack.body,sp]
    obtain ⟨xs,log,j,f,one,two,left,right⟩ := Stride.paired (p.clear a) (q.clear b)
      (fromHead a.complete.1) (fromHead b.complete.1) a.complete.2 b.complete.2 st
    obtain ⟨tr,m,d,p₁,p₂,end₁,end₂,lim⟩ := (p.access a one left).paired (q.access b two right)
      st left right
    exact ⟨_,some ys,m,d,Nat.add_le_add (Nat.add_le_add n one.cost.le) lim,
      .placed a one p₁ end₁,.placed b two p₂ end₂⟩

#print axioms Run.complete
#print axioms Run.rejected
#print axioms End.coefficients
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
