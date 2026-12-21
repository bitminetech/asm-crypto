import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeEntry
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HashPair

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open Crypto.Kzg.CellChallenge.X86_64.Guard (Enough Public)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry (Run scheduled_pair)

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}

structure Job (image : Image) (h : Invocation c l v u p ys ps es s) where
  child : Enough image (target c)
  entry : child.toEntry = h.entry
  env : child.Environment

namespace Job
variable {h : Invocation c l v u p ys ps es s} {g : Invocation c l v w p ys ps es t}

theorem machine (j : Job image h) : j.child.cpu = launch c s :=
  congrArg Crypto.Kzg.CellChallenge.X86_64.Guard.Entry.cpu j.entry

theorem args (j : Job image h) : j.child.args = Transcript.args p es :=
  congrArg Crypto.Kzg.CellChallenge.X86_64.Guard.Entry.args j.entry

def budget (j : Job image h) := 13 + Crypto.Kzg.CellChallenge.X86_64.stepBound image j.child.args

structure Segment (j : Job image h) (xs log : List Crypto.X86_64.Event) (out : Cpu) : Prop where
  setup : Path c s xs (launch c s)
  body : Run j.child j.env log out

theorem paired (left : Job image h) (right : Job image g) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ xs log a b, Segment left xs log a ∧ Segment right xs log b ∧
      xs.length = 19 ∧ log.length ≤ left.budget ∧ log.length ≤ right.budget := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
