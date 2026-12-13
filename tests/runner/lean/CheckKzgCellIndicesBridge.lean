import Reference.KzgCellIndices
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let theorems := #[
    ``Crypto.Reference.KzgCellIndices.check_number_upstream,
    ``Crypto.Reference.KzgCellIndices.upstream_batch_rejects,
    ``Crypto.Reference.KzgCellIndices.upstream_recovery_rejects,
    ``Crypto.Reference.KzgCellIndices.upstream_challenge_rejects]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in theorems do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun a => !allowed.contains a
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
