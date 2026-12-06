import Proofs.Ed25519FePow.ARM64Equal
import Proofs.Ed25519FePow.X86Equal
import Proofs.Ed25519FePow.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.Ed25519.FePow

example : Stateless.Equal ARM64.ed25519_fe_pow.requirements := ARM64.ed25519_fe_pow.equal
example : Stateless.Equal X86_64.ed25519_fe_pow.requirements := X86_64.ed25519_fe_pow.equal
example : Stateless.Equal RISCV64.ed25519_fe_pow.requirements := RISCV64.ed25519_fe_pow.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.FePow.ARM64.ed25519_fe_pow.equal,
    ``Crypto.Ed25519.FePow.X86_64.ed25519_fe_pow.equal,
    ``Crypto.Ed25519.FePow.RISCV64.ed25519_fe_pow.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
