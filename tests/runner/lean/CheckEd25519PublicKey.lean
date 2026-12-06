import Proofs.Ed25519PublicKey.ARM64Equal
import Proofs.Ed25519PublicKey.X86Equal
import Proofs.Ed25519PublicKey.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.Ed25519.PublicKey

example : Stateless.Equal ARM64.ed25519_public_key.requirements := ARM64.ed25519_public_key.equal
example : Stateless.Equal X86_64.ed25519_public_key.requirements := X86_64.ed25519_public_key.equal
example : Stateless.Equal RISCV64.ed25519_public_key.requirements := RISCV64.ed25519_public_key.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.PublicKey.ARM64.ed25519_public_key.equal,
    ``Crypto.Ed25519.PublicKey.X86_64.ed25519_public_key.equal,
    ``Crypto.Ed25519.PublicKey.RISCV64.ed25519_public_key.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
