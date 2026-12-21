import Proofs.KzgVerifyCellKzgProofBatch.BatchMeasure
import Proofs.KzgVerifyCellKzgProofBatch.ARMJourney
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Arm64 (State)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {img : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery img h outer} {xs log : List Crypto.ARM64.Imported.InstructionObservation} {out : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : State}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.ARM64 (instructionBound)

variable {totals setup callLog domain : Events} {z : State}

noncomputable def challengeLimit (img : Image) (c : Context) (l : Layout) (v : Input) (top : Crypto.Baseline.Address) :=
  let m := distinctCount v
  let n := v.commitments.size
  let start := target c + 64#64
  let data := (Columns.area l v 9).base + 8#64
  let hash := if img.fast then
      CellChallenge.ARM64.Accelerated.budget (CellChallenge.ARM64.shaBase img start)
        (top - 96#64) data (CellChallenge.digest data m n).base (start + 308#64) (messageSize m n)
    else 512 + 4000 * ((messageSize m n + 8) / 64 + 1)
  21 + (30 + 13 * m + 536 * n + 3 + hash + 3 + 247 + 7)

theorem challengeBound (j : Delivery img h outer)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    j.budget = challengeLimit img c l v (stack u).body := by
  have m : j.child.args.commitments.size = distinctCount v := by
    rw [j.args,Transcript.args,Array.size_map,ok.counts.1]
  have n : j.child.args.entries.size = v.commitments.size := by
    rw [j.args]
    exact h.content.count
  have sp : j.child.body.cpu.sp = (stack u).body := by
    change j.child.cpu.sp = _
    rw [j.machine,h.path.fields.2.2.2.1,h.path.done.state.bind.sp]
  have data : j.child.body.cpu.readReg64 .x2 = (Columns.area l v 9).base + 8#64 := by
    exact j.child.regs.2.2.1.trans (congrArg (· + 8#64)
      ((congrArg (fun s : State => s.readReg64 .x1) j.machine).trans h.path.fields.2.1))
  unfold budget CellChallenge.ARM64.Qualified.Enough.bound CellChallenge.ARM64.instructionBound
    CellChallenge.ARM64.hashBound CellChallenge.Inputs.digest
  rw [sp,data,messageLength,m,n]
  rfl

noncomputable def arithmeticLimit (img : Image) (c : Context) (l : Layout) (v : Input) (u : State) :=
  22 + (challengeLimit img c l v (stack u).body) + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget (distinctCount v) + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound (distinctCount v) + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) + Integrate.loopCost v.commitments.size +
      Combination.steps .interpolant + instructionBound 64 +
      (6 + Scale.loopCost v.commitments.size) +
      Combination.steps .scaled + instructionBound v.commitments.size

theorem termCost_eq (j : Delivery img h outer)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    termCost j a = arithmeticLimit img c l v u := by
  rw [termCost,challengeBound j ok,ok.counts.1,ok.counts.2]
  rfl

#print axioms challengeBound
#print axioms termCost_eq
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
