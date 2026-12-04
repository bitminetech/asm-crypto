import Proofs.P256ModMulEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul.equal,
    ``Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul.equal,
    ``Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
