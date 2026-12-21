import Proofs.KzgCellChallenge.Request
import Proofs.KzgVerifyCellKzgProofBatch.Transcript
import Proofs.KzgVerifyCellKzgProofBatch.Outcome

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open BatchImages.ArrayLengths (parsed_size)

noncomputable def distinctCount (v : Input) : Nat :=
  match v.commitments.zipIdx.mapM readCommitment with
  | .ok cs => (scan cs.toList).1.size
  | .error _ => 0

def messageSize (m n : Nat) := 48 + 48 * m + 2112 * n

variable {p : Prefix} {v : Input} {es : Array CosetEvals} {ps : Array KZGProof} {a : Values}

theorem Values.Valid.counts (ok : Values.Valid v p.rows.toArray es ps a) :
    p.keys.size = distinctCount v ∧ a.points.size = distinctCount v := by
  rw [distinctCount,ok.commitmentsOK,parsed_size _ _ ok.cg]
  simp [Table.Prefix.keys]

theorem messageLength (xs : CellChallenge.Inputs) :
    xs.sha.bytes.size = messageSize xs.commitments.size xs.entries.size :=
  CellChallenge.message_size _ _

#print axioms Values.Valid.counts
#print axioms messageLength
end Crypto.Kzg.VerifyCellKzgProofBatch
