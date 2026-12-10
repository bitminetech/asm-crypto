import Proofs.Ed25519FreezeEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Ed25519.Freeze.ARM64.Standard.ed25519_fe_freeze.equal,
    ``Crypto.Ed25519.Freeze.X86_64.Standard.ed25519_fe_freeze.equal,
    ``Crypto.Ed25519.Freeze.RISCV64.Standard.ed25519_fe_freeze.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
