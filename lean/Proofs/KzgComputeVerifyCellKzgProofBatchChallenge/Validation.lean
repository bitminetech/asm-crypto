import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Request

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open EthLib.Cryptography.Kzg (Bytes48 CosetEvals validateKzgG1)
open Crypto.Kzg.CellChallenge (Entry EncodedRequest)
open Crypto.Reference.KzgCellIndices (check)

/-- Each constructor records the first failed check. Later inputs remain
unconstrained on that path. -/
inductive Validation (q : Request) : BitVec 64 → Prop
  | lengths (bad : ¬ Lengths q) : Validation q 15
  | commitment (sizes : Lengths q)
      (bad : ¬ ∀ i : Fin q.m, Crypto.KzgValidateG1.status q.commitments[i.val] = 0) :
      Validation q 13
  | commitmentIndex (sizes : Lengths q)
      (valid : ∀ i : Fin q.m, Crypto.KzgValidateG1.status q.commitments[i.val] = 0)
      (bad : ¬ ∀ i : Fin q.n, q.commitmentIndices[i.val].toNat < q.m) : Validation q 17
  | cellIndex (sizes : Lengths q)
      (valid : ∀ i : Fin q.m, Crypto.KzgValidateG1.status q.commitments[i.val] = 0)
      (range : ∀ i : Fin q.n, q.commitmentIndices[i.val].toNat < q.m)
      (bad : check (indexBytes q.cellIndices) ≠ .ok) : Validation q 16
  | proof (sizes : Lengths q)
      (valid : ∀ i : Fin q.m, Crypto.KzgValidateG1.status q.commitments[i.val] = 0)
      (range : ∀ i : Fin q.n, q.commitmentIndices[i.val].toNat < q.m)
      (checked : check (indexBytes q.cellIndices) = .ok)
      (bad : ¬ ∀ i : Fin q.proofs.size, Crypto.KzgValidateG1.status q.proofs[i.val] = 0) :
      Validation q 14
  | accepted (sizes : Lengths q)
      (valid : ∀ i : Fin q.m, Crypto.KzgValidateG1.status q.commitments[i.val] = 0)
      (range : ∀ i : Fin q.n, q.commitmentIndices[i.val].toNat < q.m)
      (checked : check (indexBytes q.cellIndices) = .ok)
      (proofs : ∀ i : Fin q.proofs.size, Crypto.KzgValidateG1.status q.proofs[i.val] = 0) :
      Validation q 0

theorem validation_result {q : Request} {n : Nat} {status : BitVec 64}
    (space : required q ≤ n) (path : Validation q status) :
    reference n q = if status = 0 then decode q else (status,none) := by
  rw [pipeline,if_neg (Nat.not_lt.mpr space)]
  cases path with
  | lengths bad => rw [if_pos bad,if_neg (by decide)]
  | commitment sizes bad =>
    rw [if_neg (not_not.mpr sizes),if_pos (mt (points _).mp bad),if_neg (by decide)]
  | commitmentIndex sizes valid bad =>
    rw [if_neg (not_not.mpr sizes),if_neg (not_not.mpr ((points _).mpr valid)),
        if_pos (not_not.mp (mt (indices _ _).mp bad)),if_neg (by decide)]
  | cellIndex sizes valid range bad =>
    rw [if_neg (not_not.mpr sizes),if_neg (not_not.mpr ((points _).mpr valid)),
        if_neg ((indices _ _).mpr range),if_pos bad,if_neg (by decide)]
  | proof sizes valid range checked bad =>
    rw [if_neg (not_not.mpr sizes),if_neg (not_not.mpr ((points _).mpr valid)),
        if_neg ((indices _ _).mpr range),if_neg (not_not.mpr checked),
        if_pos (mt (points _).mp bad),if_neg (by decide)]
  | accepted sizes valid range checked proofs =>
    rw [if_neg (not_not.mpr sizes),if_neg (not_not.mpr ((points _).mpr valid)),
        if_neg ((indices _ _).mpr range),if_neg (not_not.mpr checked),
        if_neg (not_not.mpr ((points _).mpr proofs)),if_pos rfl]

theorem cell_failure {q : Request} {n : Nat} (space : required q ≤ n)
    (path : Validation q 0) (i : Fin q.cells.size)
    (bad : BlobToPoly.status (fields q.cells[i.val]) ≠ 0) :
    reference n q = (10,none) := by
  rw [validation_result space path,if_pos rfl,rejected q i bad]

theorem ready_for_hash {q : Request} {b : Buffers} {mem : Arm64.Memory}
    (space : required q ≤ b.scratch.bytes) (path : Validation q 0)
    (good : ∀ i : Fin q.cells.size, BlobToPoly.status (fields q.cells[i.val]) = 0)
    (raw : b.Payload q mem) (prepared : b.Prepared q mem) :
    ∃ es : Array Entry, es.size = q.n ∧
      EncodedRequest mem ⟨q.commitments,es⟩ (b.layout q.m es.size) ∧
      reference b.scratch.bytes q =
        (0,some (FrToBytes.referenceBytes (CellChallenge.referenceBytes q.commitments es))) := by
  have len : Lengths q := by cases path with | accepted sizes => exact sizes
  obtain ⟨vs,ok⟩ := cells_complete _ good
  obtain ⟨es,packed⟩ := pack q len _ ok
  refine ⟨es,packed.size,Buffers.encoded raw prepared packed,?_⟩
  rw [validation_result space path,if_pos rfl,success q vs es ok packed]

#print axioms validation_result
#print axioms cell_failure
#print axioms ready_for_hash
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
