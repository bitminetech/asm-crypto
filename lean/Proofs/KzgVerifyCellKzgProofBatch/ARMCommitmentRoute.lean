import Proofs.KzgVerifyCellKzgProofBatch.ARMCommitmentBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Arm64 (State)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : State} {p : Prefix}
  {key : KZGCommitment} {x : Point}

theorem Here.initial (a : Entrance.Arrays.Initial c l v t s) (entry : Entrance.Entry l v t) :
    Here c l v t .empty s := by
  obtain ⟨b,cur⟩ := Entrance.Rows.initial a entry
  exact Here.first ⟨entry.space,a.ready,by change 120 ≤ 240; decide⟩ a.args.contents b cur

theorem Visit.keep {test args body} (h : Visit c l v t p s test args body u) :
    Entrance.Arrays.Keep s u := by
  exact h.invoke.here.cursor.frame.1.trans (h.segment.saved h.invoke.start).1

theorem Visit.outcomes {w z y : State} {test args body}
    (h : Visit c l v t p s test args body u)
    (g : Visit c l v w p z test args body y)
    (left : Branch c u) (right : Branch c y) :
    (∃ key, Selected c l v t p key u ∧
      Selected c l v w p key y) ∨
    (Return c .commitments false u ∧
      Return c .commitments false y ∧ reference v = (13,none)) := by
  cases raw : validateKzgG1Point (v.commitments[p.size]'h.invoke.lt) with
  | error e =>
    obtain ⟨a,err⟩ := h.refuse left raw
    exact .inr ⟨a,(g.refuse right raw).1,err⟩
  | ok x =>
    let key : KZGCommitment := ⟨v.commitments[p.size]'h.invoke.lt⟩
    exact .inl ⟨key,h.select left rfl raw,g.select right rfl raw⟩

theorem Here.pairedExit {w z : State} (h : Here c l v t p s) (g : Here c l v w p z)
    (same : stack t = stack w) (ge : ¬p.size < v.commitments.size) :
    ∃ log, Entrance.Blocks.Path c s log (tested .commitments s) ∧
      Entrance.Blocks.Path c z log (tested .commitments z) ∧ log.length = 2 ∧
      p.size = v.commitments.size ∧ v.commitments.zipIdx.mapM readCommitment = .ok p.rows.toArray := by
  obtain ⟨log,a,b,len⟩ := h.cursor.paired g.cursor
    (h.state.bind.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.state.bind.sp.symm))
  exact ⟨log,a,b,len,(h.done ge).1,(h.done ge).2.1⟩

#print axioms Here.initial
#print axioms Visit.keep
#print axioms Visit.outcomes
#print axioms Here.pairedExit
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
