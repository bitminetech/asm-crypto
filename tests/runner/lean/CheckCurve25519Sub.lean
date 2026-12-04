import Proofs.Curve25519Sub
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Curve25519Sub.ARM64.x25519_sub.equal,
    ``Crypto.Curve25519Sub.X86_64.x25519_sub.equal,
    ``Crypto.Curve25519Sub.RISCV64.x25519_sub.equal,
    ``Crypto.Curve25519Sub.ARM64.ed25519_fe_sub.equal,
    ``Crypto.Curve25519Sub.X86_64.ed25519_fe_sub.equal,
    ``Crypto.Curve25519Sub.RISCV64.ed25519_fe_sub.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 2
