import Proofs.SHA512Update.EthLibUpdate
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Reference.SHA512Update.seeded_chain_agrees]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    unless axioms.all (fun name => allowed.contains name) do
      throwError "Forbidden axioms in {claim}: {axioms}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
