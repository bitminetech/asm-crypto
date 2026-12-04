import Proofs.Ed25519FeMul
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Ed25519.FeMul.ARM64.ed25519_fe_mul.equal,
    ``Crypto.Ed25519.FeMul.X86_64.ed25519_fe_mul.equal,
    ``Crypto.Ed25519.FeMul.RISCV64.ed25519_fe_mul.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let actual ← collectAxioms name
    let forbidden := actual.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {actual}"
  Crypto.SailClaimAudit.checkRegistered names 1
