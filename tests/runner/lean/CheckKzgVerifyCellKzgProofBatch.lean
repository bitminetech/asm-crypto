import Proofs.KzgVerifyCellKzgProofBatchEqual
import Proofs.KzgVerifyCellKzgProofBatch.ARMFPCR
import Proofs.KzgCellExamples
import Proofs.KzgCellSailAudit
import Lean.Util.CollectAxioms

set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.kzg_verify_cell_kzg_proof_batch.equal,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.kzg_verify_cell_kzg_proof_batch.equal,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.ADX.kzg_verify_cell_kzg_proof_batch.equal,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.kzg_verify_cell_kzg_proof_batch.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {toString axioms.toList}"
  Crypto.Kzg.CellSailAudit.check ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.kzg_verify_cell_kzg_proof_batch.equal
  for name in #[``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native.Call.code,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native.Call.code,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native.Call.code,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native.hashSegment,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.Examples.grants,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.Examples.witnesses,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.Examples.valid,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.Examples.frames,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.Examples.parsed,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.Examples.success] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"ENTRY PASS {name}: {toString axioms.toList}"
  for name in #[``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native.Call.realize,
      ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native.Scheduled.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"FPCR FRAME PASS {name}: {toString axioms.toList}"
