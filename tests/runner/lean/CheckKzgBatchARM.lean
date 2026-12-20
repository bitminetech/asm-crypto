import Proofs.KzgRecoverCellsAndKzgProofs.ARMRange
import Proofs.KzgBatchImages.ARMLengths
import Proofs.KzgBatchImages.ARMShortReturn
import Lean.Util.CollectAxioms

-- Checks supporting lemmas only. This file does not register a Stateless.Equal claim.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Range.linked,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Range.low_effect,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Range.high_effect,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Range.emitted,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Range.run_effect,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Range.rejected,
    ``Crypto.Kzg.BatchImages.ARM64.Lengths.linked,
    ``Crypto.Kzg.BatchImages.ARM64.Lengths.effect,
    ``Crypto.Kzg.BatchImages.ARM64.Lengths.branch,
    ``Crypto.Kzg.BatchImages.ARM64.Lengths.events,
    ``Crypto.Kzg.BatchImages.ARM64.Lengths.same_trace,
    ``Crypto.Kzg.BatchImages.ARM64.Lengths.mismatch,
    ``Crypto.Kzg.BatchImages.ARM64.blob_short_return,
    ``Crypto.Kzg.BatchImages.ARM64.cell_short_return,
    ``Crypto.Kzg.BatchImages.ARM64.recovery_short_return,
    ``Crypto.Kzg.BatchImages.ARM64.leave_image,
    ``Crypto.Kzg.BatchImages.ARM64.jump_effect,
    ``Crypto.Kzg.BatchImages.ARM64.leave_effect,
    ``Crypto.Kzg.BatchImages.ARM64.start_image,
    ``Crypto.Kzg.BatchImages.ARM64.start_effect,
    ``Crypto.Kzg.BatchResult.short,
    ``Crypto.Kzg.BatchResult.sufficient,
    ``Crypto.Kzg.BatchResult.success,
    ``Crypto.Kzg.BatchResult.no_output_on_error,
    ``Crypto.Kzg.BatchImages.blob_count,
    ``Crypto.Kzg.BatchImages.required_word,
    ``Crypto.Kzg.BatchImages.rejects_iff,
    ``Crypto.Kzg.BatchImages.blob_short,
    ``Crypto.Kzg.BatchImages.recovery_short,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.reference,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.mismatch,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.reference,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.mismatch,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.invalid_index,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.fits_of_list,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.capacity_test,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.short_result,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.sufficient_result,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.reference,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.mismatch,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.count_error,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.invalid_index,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.guard_image,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.guard_effect,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.guard_events,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.guard_same,
    ``Crypto.Kzg.BatchImages.ARM64.guard_image,
    ``Crypto.Kzg.BatchImages.ARM64.guard_effect,
    ``Crypto.Kzg.BatchImages.ARM64.guard_events,
    ``Crypto.Kzg.BatchImages.ARM64.guard_same,
    ``Crypto.Kzg.BatchImages.ARM64.report_effect,
    ``Crypto.Kzg.BatchImages.ARM64.blob_landing,
    ``Crypto.Kzg.BatchImages.ARM64.blob_short_path,
    ``Crypto.Kzg.BatchImages.ARM64.cell_landing,
    ``Crypto.Kzg.BatchImages.ARM64.cell_short_path,
    ``Crypto.Kzg.BatchImages.ARM64.recovery_landing,
    ``Crypto.Kzg.BatchImages.ARM64.recovery_short_path,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.arm64Layout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.arm64ShaPlacements,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.arm64Layout,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.arm64Layout]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
