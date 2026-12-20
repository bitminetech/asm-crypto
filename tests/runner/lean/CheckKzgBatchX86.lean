import Proofs.KzgRecoverCellsAndKzgProofs.X86Range
import Proofs.KzgBatchImages.X86Lengths
import Proofs.KzgBatchImages.X86ShortReturn
import Lean.Util.CollectAxioms

-- Checks supporting lemmas only. This file does not register a Stateless.Equal claim.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Range.linked,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Range.low_effect,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Range.high_effect,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Range.emitted,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Range.run_effect,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Range.rejected,
    ``Crypto.Kzg.BatchImages.X86_64.Lengths.linked,
    ``Crypto.Kzg.BatchImages.X86_64.Lengths.effect,
    ``Crypto.Kzg.BatchImages.X86_64.Lengths.branch,
    ``Crypto.Kzg.BatchImages.X86_64.Lengths.events,
    ``Crypto.Kzg.BatchImages.X86_64.Lengths.same_trace,
    ``Crypto.Kzg.BatchImages.X86_64.Lengths.mismatch,
    ``Crypto.Kzg.BatchImages.X86_64.blob_short_return,
    ``Crypto.Kzg.BatchImages.X86_64.cell_short_return,
    ``Crypto.Kzg.BatchImages.X86_64.recovery_short_return,
    ``Crypto.Kzg.BatchImages.X86_64.leave_image,
    ``Crypto.Kzg.BatchImages.X86_64.jump_effect,
    ``Crypto.Kzg.BatchImages.X86_64.leave_effect,
    ``Crypto.Kzg.BatchImages.X86_64.start_image,
    ``Crypto.Kzg.BatchImages.X86_64.start_effect,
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
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.guard_image,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.guard_effect,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.guard_events,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.guard_same,
    ``Crypto.Kzg.BatchImages.X86_64.guard_image,
    ``Crypto.Kzg.BatchImages.X86_64.guard_effect,
    ``Crypto.Kzg.BatchImages.X86_64.guard_events,
    ``Crypto.Kzg.BatchImages.X86_64.guard_same,
    ``Crypto.Kzg.BatchImages.X86_64.report_effect,
    ``Crypto.Kzg.BatchImages.X86_64.blob_landing,
    ``Crypto.Kzg.BatchImages.X86_64.blob_short_path,
    ``Crypto.Kzg.BatchImages.X86_64.cell_landing,
    ``Crypto.Kzg.BatchImages.X86_64.cell_short_path,
    ``Crypto.Kzg.BatchImages.X86_64.recovery_landing,
    ``Crypto.Kzg.BatchImages.X86_64.recovery_short_path,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.x86Layout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.x86ADXLayout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.x86ShaPlacements,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.x86ADXShaPlacements,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.x86Layout,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.x86ADXLayout,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.x86Layout,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.x86ADXLayout]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
