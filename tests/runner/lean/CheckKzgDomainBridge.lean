import Proofs.KzgDomain.Qualified.EthLib
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.Kzg.Domain.Qualified.canonical_and_decoded,
      ``Crypto.Kzg.Domain.Qualified.encoded_at] do
    let axioms ← collectAxioms name
    unless (axioms.filter fun axiomName => !allowed.contains axiomName).isEmpty do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
