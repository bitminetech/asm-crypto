import Proofs.P256PublicKeyEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.P256.PublicKey.ARM64.p256_public_key.equal,
    ``Crypto.P256.PublicKey.X86_64.p256_public_key.equal,
    ``Crypto.P256.PublicKey.RISCV64.p256_public_key.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
