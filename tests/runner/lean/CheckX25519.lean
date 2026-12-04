import Proofs.X25519.ARM64Equal
import Proofs.X25519.X86Equal
import Proofs.X25519.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.X25519.Ladder

example : Stateless.Equal ARM64.x25519.requirements := ARM64.x25519.equal
example : Stateless.Equal X86_64.x25519.requirements := X86_64.x25519.equal
example : Stateless.Equal RISCV64.x25519.requirements := RISCV64.x25519.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.X25519.Ladder.ARM64.x25519.equal,
    ``Crypto.X25519.Ladder.X86_64.x25519.equal,
    ``Crypto.X25519.Ladder.RISCV64.x25519.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
