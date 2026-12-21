import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengePair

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

attribute [local irreducible] launch cpu

theorem Segment.returned (seg : Segment j xs log out) :
    out.regs.get .rax = 0 ∧ out.rip = c.base + 805#64 := by
  have ret := seg.body.result.returned
  rw [j.machine] at ret
  exact ⟨seg.body.result.success,ret.trans h.path.fields.2.2.2.2⟩

theorem Segment.value (seg : Segment j xs log out) :
    toLE 32 (readLimbs out.mem (Transcript.field l v).base).value =
      toLE 32 ((computeVerifyCellKzgProofBatchChallenge p.keys p.places
        (v.indices.map indexValue).toArray ys.toArray ps.toArray).val *
          2^256 % Crypto.Kzg.FrSub.modulus) := by
  have result := seg.body.result.value
  rw [j.machine,j.args] at result
  rw [← h.content.challenge,← h.path.fields.2.2.1]
  exact result

#print axioms Segment.returned
#print axioms Segment.value
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Job
