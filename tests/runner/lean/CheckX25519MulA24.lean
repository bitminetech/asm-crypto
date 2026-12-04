import Proofs.X25519MulA24
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.X25519.MulA24.ARM64.x25519_mul_a24.equal,
    ``Crypto.X25519.MulA24.X86_64.x25519_mul_a24.equal,
    ``Crypto.X25519.MulA24.RISCV64.x25519_mul_a24.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let actual ← collectAxioms name
    let forbidden := actual.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {actual}"
  Crypto.SailClaimAudit.checkRegistered names 1
