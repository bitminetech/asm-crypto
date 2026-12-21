import Proofs.KzgVerifyCellKzgProofBatch.BatchMeasure
import Proofs.KzgVerifyCellKzgProofBatch.RISCVJourney
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {img : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery img h outer} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : CPU}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.RISCV64 (instructionBound)

variable {totals setup callLog domain : Events} {z : CPU}

noncomputable def challengeLimit (v : Input) :=
  let m := distinctCount v
  let n := v.commitments.size
  15 + ((CellChallenge.RISCV64.transcriptOps m n).length + 3 + Crypto.RISCV64.callSteps (messageSize m n) +
    3 + Crypto.Kzg.FrFromDigest.RISCV64.stepBound + CellChallenge.RISCV64.returnOps.length)

theorem challengeBound (j : Delivery img h outer)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    j.budget = challengeLimit v := by
  have m : j.child.args.commitments.size = distinctCount v := by
    rw [j.args,Transcript.args,Array.size_map,ok.counts.1]
  have n : j.child.args.entries.size = v.commitments.size := by
    rw [j.args]
    exact h.content.count
  unfold budget Crypto.Kzg.CellChallenge.RISCV64.instructionBound
  rw [messageLength,m,n]
  rfl

noncomputable def arithmeticLimit (v : Input) :=
  28 + (challengeLimit v) + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget (distinctCount v) + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound (distinctCount v) + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) + Integrate.loopCost v.commitments.size +
      Combination.steps .interpolant + instructionBound 64 +
      (9 + Scale.loopCost v.commitments.size) +
      Combination.steps .scaled + instructionBound v.commitments.size

theorem termCost_eq (j : Delivery img h outer)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    termCost j a = arithmeticLimit v := by
  rw [termCost,challengeBound j ok,ok.counts.1,ok.counts.2]
  rfl

#print axioms challengeBound
#print axioms termCost_eq
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
