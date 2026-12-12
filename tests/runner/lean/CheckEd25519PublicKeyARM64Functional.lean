import Proofs.Ed25519PublicKey.ARM64QualifiedImageClosure
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.PublicKey.ARM64.Qualified.physicalResult,
    ``Crypto.Ed25519.PublicKey.ARM64.Qualified.physicalRaceFree,
    ``Crypto.Ed25519.PublicKey.ARM64.Qualified.physicalEffects,
    ``Crypto.Ed25519.PublicKey.ARM64.Qualified.Framed.keepsFPCR]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
