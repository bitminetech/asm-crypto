import Proofs.ModularAdd
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.P256.ModAdd.ARM64.Standard.p256_mod_add.equal,
    ``Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add.equal,
    ``Crypto.Ed25519.ScalarAdd.ARM64.ed25519_scalar_add.equal,
    ``Crypto.P256.ModAdd.X86_64.Standard.p256_mod_add.equal,
    ``Crypto.Secp256k1.ModAdd.X86_64.secp256k1_mod_add.equal,
    ``Crypto.Ed25519.ScalarAdd.X86_64.ed25519_scalar_add.equal,
    ``Crypto.P256.ModAdd.RISCV64.Standard.p256_mod_add.equal,
    ``Crypto.Secp256k1.ModAdd.RISCV64.secp256k1_mod_add.equal,
    ``Crypto.Ed25519.ScalarAdd.RISCV64.ed25519_scalar_add.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 3
