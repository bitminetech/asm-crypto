import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeEntry
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHashPair

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Crypto.Kzg.CellChallenge.RISCV64.Qualified (Enough Public)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry (Run scheduled_pair)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}

structure Job (image : Image) (h : Invocation c l v u p ys ps es s) where
  child : Enough image (target c)
  entry : child.toEntry = h.entry
  env : child.Environment

namespace Job
variable {h : Invocation c l v u p ys ps es s} {g : Invocation c l v w p ys ps es t}

attribute [local irreducible] launch cpu

private theorem entry_cpu (h : Invocation c l v u p ys ps es s) :
    h.entry.cpu = launch c s := by
  unfold Invocation.entry
  rfl

theorem machine (j : Job image h) : j.child.cpu = launch c s :=
  (congrArg Crypto.Kzg.CellChallenge.RISCV64.Qualified.Entry.cpu j.entry).trans (entry_cpu h)

theorem args (j : Job image h) : j.child.args = Transcript.args p es :=
  congrArg Crypto.Kzg.CellChallenge.RISCV64.Qualified.Entry.args j.entry

def budget (j : Job image h) := 15 + Crypto.Kzg.CellChallenge.RISCV64.instructionBound j.child.args

structure Segment (j : Job image h) (xs log : List (List Crypto.RISCV64.Access)) (out : (CPU × Crypto.RISCV64.SailPort.Machine)) : Prop where
  setup : Path c s xs (launch c s)
  body : Run j.child j.env log out

theorem paired (left : Job image h) (right : Job image g) (sp : s.reg 2 = t.reg 2) :
    ∃ xs log a b, Segment left xs log a ∧ Segment right xs log b ∧
      xs.length = 28 ∧ log.length ≤ left.budget ∧ log.length ≤ right.budget := by
  obtain ⟨xs,first,second,count⟩ := h.path.pair g.path sp
  have publicData : Public left.child.toEntry right.child.toEntry := by
    rw [left.entry,right.entry]
    exact h.same g sp
  obtain ⟨log,a,b,x,y⟩ := scheduled_pair publicData left.env right.env
  exact ⟨xs,log,a,b,⟨first,x⟩,⟨second,y⟩,count,x.bound,y.bound⟩

#print axioms machine
#print axioms args
#print axioms paired
end Job
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
