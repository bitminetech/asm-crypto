import Proofs.KzgRecoverCellsAndKzgProofsEqual
import Proofs.KzgRecoverCellsAndKzgProofs.ARMFPCR
import Proofs.KzgCellExamples
import Proofs.KzgCellSailAudit
import Lean.Util.CollectAxioms

set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.kzg_recover_cells_and_kzg_proofs.equal,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.kzg_recover_cells_and_kzg_proofs.equal,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.ADX.kzg_recover_cells_and_kzg_proofs.equal,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.kzg_recover_cells_and_kzg_proofs.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {toString axioms.toList}"
  Crypto.Kzg.CellSailAudit.check ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.kzg_recover_cells_and_kzg_proofs.equal
  for name in #[``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native.Call.code,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native.Call.code,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native.Call.code,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native.executionSegments,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.Examples.grants,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.Examples.witnesses,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.Examples.frames,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.Examples.valid,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.Examples.zero_parsed,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.Examples.success] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"ENTRY PASS {name}: {toString axioms.toList}"
  for name in #[``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native.Call.realize,
      ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native.Scheduled.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"FPCR FRAME PASS {name}: {toString axioms.toList}"
