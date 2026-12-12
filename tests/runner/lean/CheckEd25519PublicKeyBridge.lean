import Proofs.Ed25519PublicKey.ReferenceBridge
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.Expand.sha512_seed,
    ``Crypto.Ed25519.PublicKey.basePointBytes_literal,
    ``Crypto.Ed25519.PublicKey.basePointBytes_fields,
    ``Crypto.Ed25519.PublicKey.basePointBytes_formed,
    ``Crypto.Ed25519.PublicKey.rfc_scalar,
    ``Crypto.Ed25519.PublicKey.rfc_child_composition]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
