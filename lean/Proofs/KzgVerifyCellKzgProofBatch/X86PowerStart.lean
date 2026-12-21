import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeSaved
import Proofs.KzgVerifyCellKzgProofBatch.Powers
import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptEncode

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Job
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
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {j : Job image h} {xs log : List Crypto.X86_64.Event} {out : Cpu}

theorem Segment.progress (seg : Segment j xs log out) :
    Powers.Progress l v (Powers.challenge v p ys ps) 0 (Crypto.X86_64.byteView out.mem) := by
  apply Powers.start
  rw [VerifyBlobKzgProofBatch.X86_64.Serializer.residue_view]
  exact seg.value

#print axioms Segment.progress
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Job
