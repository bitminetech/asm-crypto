import Proofs.KzgVerifyBlobKzgProofBatch.Result
import Proofs.KzgRecoverCellsAndKzgProofs.Result
import Proofs.KzgVerifyCellKzgProofBatch.Pairing
import Lean.Util.CollectAxioms

-- Checks supporting lemmas only. This file does not register a Stateless.Equal claim.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.BatchImages.Workspace.blob_extents,
    ``Crypto.Kzg.BatchImages.Workspace.cell_extents,
    ``Crypto.Kzg.BatchImages.Workspace.cell_pairing,
    ``Crypto.Kzg.BatchImages.Workspace.recovery_extents,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.badOrder_upstream,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.order_error,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.valid_missing,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.short_polynomial,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.zero_polynomial,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.scan_upstream,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.distinct_sizes,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.distinct_indices,
    ``Crypto.Kzg.BatchImages.ArrayLengths.parsed_size,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.coefficients,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.reference_fk20,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.collect_size,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.collect_all,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.combine_ok,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.combine_call,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.verdict_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.reference_pairing,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.unique_retained,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.checked,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.reference_core,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.weights_size,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.shift_valid,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.core_equation,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.reference_pairing,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.call_interpolate,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.scalar_product,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.add_scaled,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.cell_width,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.scalar_calls,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.step,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.interpolated,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.overflow_case,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.cell_scratch,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.digest_call_result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Challenge.message_fits,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Challenge.digest_call_result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Challenge.buffers]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
