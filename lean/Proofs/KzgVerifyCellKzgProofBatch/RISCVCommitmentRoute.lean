import Proofs.KzgVerifyCellKzgProofBatch.RISCVCommitmentBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)

variable {c : Context} {l : Layout} {v : Input} {s t u : CPU} {p : Prefix}
  {key : KZGCommitment} {x : Point}

theorem Here.initial (a : Entrance.Arrays.Initial c l v t s) (entry : Entrance.Entry l v t)
    (rights : Grants c .commitments .test s) :
    Here c l v t .empty s := by
  obtain ⟨b,cur⟩ := Entrance.Rows.initial a entry rights
  exact Here.first ⟨entry.space,a.ready,by change 120 ≤ 288; decide⟩ a.args.contents b cur

theorem Visit.keep {env m test args body f} (h : Visit c l v t p s env m test args body f u) :
    Entrance.Arrays.Keep s (after (keyRow l v p) c (tested .commitments s) u) := by
  exact h.invoke.here.cursor.frame.1.trans (h.segment.saved h.invoke.start).1

theorem Visit.outcomes {w z y : CPU} {env m test args body f envT n j}
    (h : Visit c l v t p s env m test args body f u)
    (g : Visit c l v w p z envT n test args body j y)
    (left : Branch c (after (keyRow l v p) c (tested .commitments s) u)) (right : Branch c (after (keyRow l v p) c (tested .commitments z) y)) :
    (∃ key, Selected c l v t p key (after (keyRow l v p) c (tested .commitments s) u) ∧
      Selected c l v w p key (after (keyRow l v p) c (tested .commitments z) y)) ∨
    (Return c .commitments false (after (keyRow l v p) c (tested .commitments s) u) ∧
      Return c .commitments false (after (keyRow l v p) c (tested .commitments z) y) ∧ reference v = (13,none)) := by
  cases raw : validateKzgG1Point (v.commitments[p.size]'h.invoke.lt) with
  | error e =>
    obtain ⟨a,err⟩ := h.refuse left raw
    exact .inr ⟨a,(g.refuse right raw).1,err⟩
  | ok x =>
    let key : KZGCommitment := ⟨v.commitments[p.size]'h.invoke.lt⟩
    exact .inl ⟨key,h.select left rfl raw,g.select right rfl raw⟩

theorem Here.pairedExit {w z : CPU} (h : Here c l v t p s) (g : Here c l v w p z)
    (ge : ¬p.size < v.commitments.size) :
    ∃ log, Entrance.Blocks.Path c s log (tested .commitments s) ∧
      Entrance.Blocks.Path c z log (tested .commitments z) ∧ log.length = 1 ∧
      p.size = v.commitments.size ∧ v.commitments.zipIdx.mapM readCommitment = .ok p.rows.toArray := by
  obtain ⟨log,a,b,len⟩ := h.cursor.paired g.cursor
  exact ⟨log,a,b,len,(h.done ge).1,(h.done ge).2.1⟩

#print axioms Here.initial
#print axioms Visit.keep
#print axioms Visit.outcomes
#print axioms Here.pairedExit
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
