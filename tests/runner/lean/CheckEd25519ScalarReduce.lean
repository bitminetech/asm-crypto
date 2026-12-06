import Proofs.Ed25519ScalarReduceEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Ed25519.ScalarReduce.ARM64.ed25519_scalar_reduce.equal,
    ``Crypto.Ed25519.ScalarReduce.X86_64.ed25519_scalar_reduce.equal,
    ``Crypto.Ed25519.ScalarReduce.RISCV64.ed25519_scalar_reduce.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
