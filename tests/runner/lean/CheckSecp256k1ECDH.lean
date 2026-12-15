import Proofs.Secp256k1ECDH
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.ECDH.ARM64.secp256k1_ecdh.equal,
    ``Crypto.Secp256k1.ECDH.X86_64.secp256k1_ecdh.equal,
    ``Crypto.Secp256k1.ECDH.RISCV64.secp256k1_ecdh.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
