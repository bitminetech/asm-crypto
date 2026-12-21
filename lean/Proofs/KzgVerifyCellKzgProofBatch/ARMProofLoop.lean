import Proofs.KzgVerifyCellKzgProofBatch.ARMProofStep

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Proofs
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch)
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Crypto.KzgValidateG1.ARM64 (instructionBound)
open Crypto.BlsMillerLoop (Stack)
open Crypto.ARM64.Imported (InstructionObservation)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

abbrev Reach (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) (ys : List CosetEvals) :=
  (traversal c l v t p ys).Reach
abbrev Run (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) (ys : List CosetEvals) :=
  (traversal c l v t p ys).Run v.commitments.size

structure Supply (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) (ys : List CosetEvals) (first : State) : Prop where
  entry : ∀ {rs ps s}, Reach c l v t p ys first rs ps s → ps.length < v.commitments.size →
    Invoke c l v t p ys ps s
  returnSite : ∀ {rs ps s test args body u}, Reach c l v t p ys first rs ps s →
    Visit c l v t p ys ps s test args body u → Post c t u

variable {first other : State} {rs : List Trace}

theorem keep (h : Reach c l v t p ys first rs ps s) : Entrance.Arrays.Keep first s := by
  induction h with
  | start => unfold Entrance.Arrays.Keep; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | append _ step _ ih => exact ih.trans (Step.next step).2

theorem Supply.rule (a : Supply c l v t p ys first) (b : Supply c l v w p ys other)
    (same : stack t = stack w) :
    ValidationLoop.Pair (traversal c l v t p ys) (traversal c l v w p ys) first other
      v.commitments.size (allowance c) := by
  constructor
  · intro rs ps s z h g lt
    obtain ⟨test,args,body,u,q,_,left,right⟩ := (a.entry h lt).paired (b.entry g lt) same
    obtain ⟨r,signal,out,last,len,l,m⟩ := left.step right same (a.returnSite h left) (b.returnSite g right)
    refine ⟨r,signal,out,last,len,l,m,?_⟩
    intro y eq
    subst signal
    exact ⟨l.next.1,m.next.1⟩
  · intro rs ps s z h g ge
    have left : Here c l v t p ys ps s := h.here
    have right : Here c l v w p ys ps z := g.here
    obtain ⟨log,l,r,len⟩ := left.cursor.paired right.cursor
      (left.state.bind.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans right.state.bind.sp.symm))
    exact ⟨log,_,_,by omega,(left.done ge).1,⟨l,rfl⟩,⟨r,rfl⟩⟩

theorem Supply.paired (a : Supply c l v t p ys first) (b : Supply c l v w p ys other)
    (same : stack t = stack w)
    (h : Here c l v t p ys [] first) (g : Here c l v w p ys [] other) :
    ∃ log code out last, ValidationLog.length log ≤ v.commitments.size * allowance c + 3 ∧
      Run c l v t p ys first log code out ∧ Run c l v w p ys other log code last :=
  (a.rule b same).paired h g

#print axioms keep
#print axioms Supply.rule
#print axioms Supply.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Proofs
