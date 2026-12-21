import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengePair

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Job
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
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {j : Job image h} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

attribute [local irreducible] launch cpu

theorem Segment.returned (seg : Segment j xs log out) :
    out.1.reg 10#5 = 0 ∧ out.1.pc = c.base + 528#64 := by
  have ret := seg.body.result.pc
  rw [j.machine] at ret
  exact ⟨seg.body.result.success,ret.trans h.path.fields.2.2.2.2⟩

theorem Segment.value (seg : Segment j xs log out) :
    encode (readLimbs out.1.mem (Transcript.field l v).base) =
      toLE 32 ((computeVerifyCellKzgProofBatchChallenge p.keys p.places
        (v.indices.map indexValue).toArray ys.toArray ps.toArray).val *
          2^256 % Crypto.Kzg.FrSub.modulus) := by
  have result := seg.body.result.value
  rw [j.machine,j.args] at result
  rw [← h.content.challenge,← h.path.fields.2.2.1]
  exact result

#print axioms Segment.returned
#print axioms Segment.value
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Job
