import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengePair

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

attribute [local irreducible] launch cpu

theorem Segment.returned (seg : Segment j env xs log out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.base + 688#64 := by
  have ret := seg.body.result.returned
  rw [j.machine] at ret
  exact ⟨seg.body.result.status,ret.trans h.path.fields.2.2.2.2⟩

theorem Segment.value (seg : Segment j env xs log out) :
    encode (readLimbs out.mem (Transcript.field l v).base) =
      toLE 32 ((computeVerifyCellKzgProofBatchChallenge p.keys p.places
        (v.indices.map indexValue).toArray ys.toArray ps.toArray).val *
          2^256 % Crypto.Kzg.FrSub.modulus) := by
  have result := seg.body.result.value
  rw [j.machine,j.args] at result
  rw [← h.content.challenge,← h.path.fields.2.2.1]
  exact result

#print axioms Segment.returned
#print axioms Segment.value
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Job
