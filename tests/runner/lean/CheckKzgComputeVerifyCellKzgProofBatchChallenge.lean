import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFPCR
import Proofs.KzgComputeVerifyCellKzgProofBatchChallengeEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.kzg_compute_verify_cell_kzg_proof_batch_challenge.equal,
    ``Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.kzg_compute_verify_cell_kzg_proof_batch_challenge.equal,
    ``Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.kzg_compute_verify_cell_kzg_proof_batch_challenge.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.check ``Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.kzg_compute_verify_cell_kzg_proof_batch_challenge.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.execution_framed] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
