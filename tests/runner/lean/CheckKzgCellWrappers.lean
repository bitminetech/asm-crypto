import Proofs.KzgVerifyCellKzgProofBatch.Examples
import Proofs.KzgRecoverCellsAndKzgProofs.Examples
import Proofs.KzgVerifyCellKzgProofBatch.Linear
import Proofs.KzgBatchImages.ARMIndexFlow
import Proofs.KzgVerifyCellKzgProofBatch.ARMReject
import Proofs.KzgVerifyCellKzgProofBatch.ARMFinish
import Proofs.KzgRecoverCellsAndKzgProofs.ARMReject
import Proofs.KzgRecoverCellsAndKzgProofs.ARMFinish
import Proofs.KzgBatchImages.X86IndexFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86Reject
import Proofs.KzgVerifyCellKzgProofBatch.X86Finish
import Proofs.KzgRecoverCellsAndKzgProofs.X86Reject
import Proofs.KzgRecoverCellsAndKzgProofs.X86Finish
import Proofs.KzgBatchImages.RISCVIndexFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVReject
import Proofs.KzgVerifyCellKzgProofBatch.RISCVFinish
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReject
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFinish
import Lean.Util.CollectAxioms

-- Supporting theorems for both wrappers. Only the completed baseline can issue an equal receipt.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyCellKzgProofBatch.exits,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Parsed.pairing,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Parsed.values,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Values.Valid.linear,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Values.Valid.reference,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Examples.success,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Layout.Contents.keep,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Layout.Contents.capacity,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Layout.Contents.counts,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Layout.Valid.reads,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Packet.answer,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Packet.inputs,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Packet.same,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.pairing_frame,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Counts.Rule.paired,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Counts.Rule.rejected,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.exits,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.decision,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.rejection,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.Recovered.unique,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.Layout.Valid.fk20,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.Layout.Contents.keep,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.Layout.Contents.counts,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.Layout.finish,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.Examples.success,
    ``Crypto.Kzg.BatchImages.CellData.keep,
    ``Crypto.Kzg.BatchImages.CellData.pointers,
    ``Crypto.Kzg.BatchImages.CellData.counts,
    ``Crypto.Kzg.BatchImages.IndexCheck.Stored.decode,
    ``Crypto.Kzg.BatchImages.IndexCheck.Request.result,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Linear.ready,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Linear.Stored.inputs,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.Linear.Stored.result,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.CountChecks.rule,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.CountChecks.image,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.CountChecks.returned,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Finish.linked,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Finish.paired,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Finish.returned,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate.result,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate.paired,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate.image,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate.returned,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Finish.linked,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Finish.paired,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Finish.returned,
    ``Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls.all_sites,
    ``Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls.call_replay,
    ``Crypto.Kzg.BatchImages.IndexCheck.ARM64.dispatch,
    ``Crypto.Kzg.BatchImages.IndexCheck.ARM64.linked,
    ``Crypto.Kzg.BatchImages.IndexCheck.ARM64.route,
    ``Crypto.Kzg.BatchImages.IndexCheck.ARM64.Entry.run,
    ``Crypto.Kzg.BatchImages.IndexCheck.ARM64.Entry.paired,
    ``Crypto.Kzg.BatchImages.IndexCheck.ARM64.returned,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.CountChecks.rule,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.CountChecks.image,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.CountChecks.returned,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Finish.linked,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Finish.paired,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Finish.returned,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate.result,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate.paired,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate.image,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate.returned,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Finish.linked,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Finish.paired,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Finish.returned,
    ``Crypto.Kzg.BatchImages.CellRoutine.X86_64.Calls.all_sites,
    ``Crypto.Kzg.BatchImages.CellRoutine.X86_64.Calls.call_replay,
    ``Crypto.Kzg.BatchImages.IndexCheck.X86_64.dispatch,
    ``Crypto.Kzg.BatchImages.IndexCheck.X86_64.linked,
    ``Crypto.Kzg.BatchImages.IndexCheck.X86_64.route,
    ``Crypto.Kzg.BatchImages.IndexCheck.X86_64.Entry.run,
    ``Crypto.Kzg.BatchImages.IndexCheck.X86_64.Entry.paired,
    ``Crypto.Kzg.BatchImages.IndexCheck.X86_64.returned,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.CountChecks.rule,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.CountChecks.image,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.CountChecks.returned,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Finish.linked,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Finish.paired,
    ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Finish.returned,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate.result,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate.paired,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate.image,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate.returned,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Finish.linked,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Finish.paired,
    ``Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Finish.returned,
    ``Crypto.Kzg.BatchImages.CellRoutine.RISCV64.Calls.all_sites,
    ``Crypto.Kzg.BatchImages.CellRoutine.RISCV64.Calls.call_replay,
    ``Crypto.Kzg.BatchImages.IndexCheck.RISCV64.dispatch,
    ``Crypto.Kzg.BatchImages.IndexCheck.RISCV64.linked,
    ``Crypto.Kzg.BatchImages.IndexCheck.RISCV64.route,
    ``Crypto.Kzg.BatchImages.IndexCheck.RISCV64.Entry.run,
    ``Crypto.Kzg.BatchImages.IndexCheck.RISCV64.Entry.paired,
    ``Crypto.Kzg.BatchImages.IndexCheck.RISCV64.returned]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun ax => !allowed.contains ax
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name} {forbidden}"
    logInfo m!"AXIOMS PASS {name} {axioms}"
