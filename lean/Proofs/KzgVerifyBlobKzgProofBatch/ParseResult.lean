import Proofs.KzgVerifyBlobKzgProofBatch.BlobRow
import Proofs.KzgVerifyBlobKzgProofBatch.Failure
import Proofs.KzgVerifyBlobKzgProof.Values

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (Blob blobToPolynomial Bytes48 validateKzgG1Point)

structure Parsed (r : BlobRow) (b : Blob) (m : Arm64.Memory) (code : BitVec 64) : Prop where
  status : code = BlobToPoly.status (fields b)
  filled : ∀ j < (writtenPrefix (fields b)).length,
    some (toLE 32 (Fft.cells r.poly m j)) = (writtenPrefix (fields b))[j]?

variable {r : BlobRow} {b : Blob} {m : Arm64.Memory} {code : BitVec 64}

private theorem invalid (bad : BlobToPoly.status (fields b) ≠ 0) :
    blobToPolynomial b = .error (.invalidFieldElement (some (0 + (writtenPrefix (fields b)).length))) := by
  have short : (writtenPrefix (fields b)).length ≠ (fields b).length := fun eq => bad (if_pos eq)
  have e := ComputeCells.parser b
  change (writtenPrefix (ComputeCells.fields b)).length ≠ (ComputeCells.fields b).length at short
  rw [BlobToPoly.prefixOutcome,if_neg short] at e
  cases h : blobToPolynomial b <;> rw [h] at e <;> cases e
  rfl

theorem Parsed.result (h : Parsed r b m code) :
    (code = 0 ∧ Fft.Canonical r.poly m 4096 ∧
      blobToPolynomial b = .ok (Fft.values r.poly m 4096).toArray) ∨
    (code = 10 ∧ blobToPolynomial b =
      .error (.invalidFieldElement (some (0 + (writtenPrefix (fields b)).length)))) := by
  by_cases ok : code = 0
  · refine .inl ⟨ok,BlobToKzgCommitment.accepted (r := r.poly) (m := m) (blob := b)
      (h.status.symm.trans ok) h.filled ?_⟩
    intro i
    exact (Crypto.P256.ModAdd.ARM64.readLimbs m (BatchInverse.slot r.poly i).base).value_lt
  · have bad : BlobToPoly.status (fields b) ≠ 0 := fun eq => ok (h.status.trans eq)
    refine .inr ⟨?_,invalid bad⟩
    rw [h.status]
    unfold BlobToPoly.status at bad ⊢
    split at bad
    · exact False.elim (bad rfl)
    · rename_i w
      exact if_neg w

theorem Parsed.failure {v : Input} {a : Batch} (pre : Prefix v r.index a)
    (lt : r.index < v.blobs.size) {c}
    (commitment : validateKzgG1Point (v.commitments[r.index]'(lt.trans_eq pre.commitments.symm)) = .ok c)
    (h : Parsed r v.blobs[r.index] m code) (bad : code ≠ 0) :
    code = Check.parse.raw ∧ Failed v r.index a .parse ∧ reference v = (10,none) := by
  obtain ⟨raw,err⟩ := h.result.resolve_left (fun good => bad good.1)
  have failed : Failed v r.index a .parse := ⟨pre,lt,.parse commitment err⟩
  exact ⟨raw,failed,failed.answer⟩

#print axioms Parsed.result
#print axioms Parsed.failure
end Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow
