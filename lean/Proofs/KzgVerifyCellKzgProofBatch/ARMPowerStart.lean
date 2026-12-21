import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeSaved
import Proofs.KzgVerifyCellKzgProofBatch.Powers

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Job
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
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {j : Job image h} {env : j.child.Environment} {xs log : List Crypto.ARM64.Imported.InstructionObservation} {out : State}

theorem Segment.progress (seg : Segment j env xs log out) :
    Powers.Progress l v (Powers.challenge v p ys ps) 0 out.mem := by
  apply Powers.start
  exact seg.value

#print axioms Segment.progress
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Job
