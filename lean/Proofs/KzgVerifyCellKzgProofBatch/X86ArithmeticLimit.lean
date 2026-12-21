import Proofs.KzgVerifyCellKzgProofBatch.BatchMeasure
import Proofs.KzgVerifyCellKzgProofBatch.X86Journey
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
open Crypto.X86_64
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {c : Context} {l : Layout} {v : Input} {s u : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {img : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery img h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : Cpu}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.X86_64 (instructionBound)

variable {totals setup callLog domain : Events} {z : Cpu}

noncomputable def challengeLimit (img : Image) (v : Input) :=
  let m := distinctCount v
  let n := v.commitments.size
  13 + (45 + m * 56 + n * 2118 + 4 + CellChallenge.X86_64.hashSteps img (messageSize m n) +
    3 + Crypto.Kzg.FrFromDigest.X86_64.stepBound + 8)

theorem challengeBound (j : Delivery img h outer)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    j.budget = challengeLimit img v := by
  have m : j.child.args.commitments.size = distinctCount v := by
    rw [j.args,Transcript.args,Array.size_map,ok.counts.1]
  have n : j.child.args.entries.size = v.commitments.size := by
    rw [j.args]
    exact h.content.count
  unfold budget Crypto.Kzg.CellChallenge.X86_64.stepBound
  rw [messageLength,m,n]
  rfl

noncomputable def arithmeticLimit (img : Image) (c : Context) (v : Input) :=
  19 + (challengeLimit img v) + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget (distinctCount v) + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound (distinctCount v) + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) + Integrate.loopCost c v.commitments.size +
      Combination.steps .interpolant + instructionBound 64 +
      (5 + Scale.loopCost v.commitments.size) +
      Combination.steps .scaled + instructionBound v.commitments.size

theorem termCost_eq (j : Delivery img h outer)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    termCost j a = arithmeticLimit img c v := by
  rw [termCost,challengeBound j ok,ok.counts.1,ok.counts.2]
  rfl

#print axioms challengeBound
#print axioms termCost_eq
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
