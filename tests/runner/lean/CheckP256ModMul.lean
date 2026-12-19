import Proofs.P256ModMulEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.P256.ModMul.ARM64.Standard.p256_mod_mul.equal,
    ``Crypto.P256.ModMul.X86_64.Standard.p256_mod_mul.equal,
    ``Crypto.P256.ModMul.RISCV64.Standard.p256_mod_mul.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
