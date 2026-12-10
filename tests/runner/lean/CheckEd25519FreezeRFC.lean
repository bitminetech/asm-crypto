import Reference.Ed25519FreezeRFC
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let names := #[``Crypto.Ed25519.Freeze.modulus_eq_rfc,
    ``Crypto.Ed25519.Freeze.rfcFreeze_value,
    ``Crypto.Ed25519.Freeze.rfcFreeze_canonical]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
