import Proofs.ModularSub
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.P256.ModSub.ARM64.Standard.p256_mod_sub.equal,
    ``Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub.equal,
    ``Crypto.P256.ModSub.X86_64.Standard.p256_mod_sub.equal,
    ``Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub.equal,
    ``Crypto.P256.ModSub.RISCV64.Standard.p256_mod_sub.equal,
    ``Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 2
