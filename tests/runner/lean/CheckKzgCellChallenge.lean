import Proofs.KzgCellChallenge
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.CellChallenge.ARM64.kzg_cell_challenge.equal,
    ``Crypto.Kzg.CellChallenge.X86_64.kzg_cell_challenge.equal,
    ``Crypto.Kzg.CellChallenge.RISCV64.kzg_cell_challenge.equal]
  for name in names do
    let axioms ← collectAxioms name
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
