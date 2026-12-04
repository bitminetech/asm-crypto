import Proofs.KzgCellIndices
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.KzgCellIndices.ARM64.kzg_check_cell_indices.equal,
    ``Crypto.KzgCellIndices.X86_64.kzg_check_cell_indices.equal,
    ``Crypto.KzgCellIndices.RISCV64.kzg_check_cell_indices.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
