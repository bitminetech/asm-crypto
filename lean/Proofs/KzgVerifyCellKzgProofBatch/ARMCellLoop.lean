import Proofs.KzgVerifyCellKzgProofBatch.ARMCellStep

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Cells
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.ARM64 (CellVerifierSite SerialResult)
open Crypto.ARM64.Imported (InstructionObservation)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {y : CosetEvals}

abbrev Reach (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) :=
  (traversal c l v t p).Reach
abbrev Run (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) :=
  (traversal c l v t p).Run v.commitments.size

structure Supply (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) (first : State) : Prop where
  entry : ∀ {rs ys s}, Reach c l v t p first rs ys s → ys.length < v.commitments.size →
    Invoke c l v t p ys s
  returnSite : ∀ {rs ys s test args body u}, Reach c l v t p first rs ys s →
    Visit c l v t p ys s test args body u → Post c t u

variable {first other : State} {rs : List Trace}

theorem keep (h : Reach c l v t p first rs ys s) : Entrance.Arrays.Keep first s := by
  induction h with
  | start => unfold Entrance.Arrays.Keep; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | append _ step _ ih => exact ih.trans (Step.next step).2

theorem Supply.rule (a : Supply c l v t p first) (b : Supply c l v w p other)
    (same : stack t = stack w) :
    ValidationLoop.Pair (traversal c l v t p) (traversal c l v w p) first other
      v.commitments.size allowance := by
  constructor
  · intro rs ys s z h g lt
    obtain ⟨test,args,body,u,q,left,right⟩ := (a.entry h lt).paired (b.entry g lt) same
    obtain ⟨r,signal,out,last,len,l,m⟩ := left.step right same (a.returnSite h left) (b.returnSite g right)
    refine ⟨r,signal,out,last,len,l,m,?_⟩
    intro y eq
    subst signal
    exact ⟨l.next.1,m.next.1⟩
  · intro rs ys s z h g ge
    have left : Here c l v t p ys s := h.here
    have right : Here c l v w p ys z := g.here
    obtain ⟨log,l,r,len⟩ := left.cursor.paired right.cursor
      (left.state.bind.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans right.state.bind.sp.symm))
    exact ⟨log,_,_,by omega,(left.done ge).1,⟨l,rfl⟩,⟨r,rfl⟩⟩

theorem Supply.paired (a : Supply c l v t p first) (b : Supply c l v w p other)
    (same : stack t = stack w)
    (h : Here c l v t p [] first) (g : Here c l v w p [] other) :
    ∃ log code out last, ValidationLog.length log ≤ v.commitments.size * allowance + 3 ∧
      Run c l v t p first log code out ∧ Run c l v w p other log code last :=
  (a.rule b same).paired h g

#print axioms keep
#print axioms Supply.rule
#print axioms Supply.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Cells
