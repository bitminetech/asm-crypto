import Proofs.Secp256k1Decompress
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Decompress.ARM64.secp256k1_decompress.equal,
    ``Crypto.Secp256k1.Decompress.X86_64.secp256k1_decompress.equal,
    ``Crypto.Secp256k1.Decompress.RISCV64.secp256k1_decompress.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
