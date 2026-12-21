import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeEntry
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHashPair

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Arm64 (State)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Crypto.Kzg.CellChallenge.ARM64.Qualified (Enough Public)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry (Run scheduled_pair)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}

structure Job (image : Image) (h : Invocation c l v u p ys ps es s) where
  child : Enough image (target c)
  entry : child.toEntry = h.entry
  fp : BitVec 32

namespace Job
variable {h : Invocation c l v u p ys ps es s} {g : Invocation c l v w p ys ps es t}

attribute [local irreducible] launch cpu

private theorem entry_cpu (h : Invocation c l v u p ys ps es s) :
    h.entry.cpu = launch c s := by
  unfold Invocation.entry
  rfl

theorem machine (j : Job image h) : j.child.cpu = launch c s :=
  (congrArg Crypto.Kzg.CellChallenge.ARM64.Qualified.Entry.cpu j.entry).trans (entry_cpu h)

theorem args (j : Job image h) : j.child.args = Transcript.args p es :=
  congrArg Crypto.Kzg.CellChallenge.ARM64.Qualified.Entry.args j.entry

noncomputable def budget (j : Job image h) := j.child.bound

structure Segment (j : Job image h) (env : j.child.Environment) (xs log : List Crypto.ARM64.Imported.InstructionObservation) (out : State) : Prop where
  setup : Path c s xs (launch c s)
  body : Run j.child env j.fp log out

theorem paired (left : Job image h) (right : Job image g) (aEnv : left.child.Environment)
    (bEnv : right.child.Environment) (sp : s.sp = t.sp) :
    ∃ xs log a b, Segment left aEnv xs log a ∧ Segment right bEnv xs log b ∧
      xs.length = 22 ∧ log.length ≤ left.budget ∧ log.length ≤ right.budget := by
  obtain ⟨xs,first,second,count⟩ := h.path.pair g.path sp
  have publicData : Public left.child.toEntry right.child.toEntry := by
    rw [left.entry,right.entry]
    exact h.same g sp
  obtain ⟨log,a,b,x,y⟩ := scheduled_pair publicData aEnv bEnv left.fp right.fp
  exact ⟨xs,log,a,b,⟨first,x⟩,⟨second,y⟩,count,x.bound,y.bound⟩

#print axioms machine
#print axioms args
#print axioms paired
end Job
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
