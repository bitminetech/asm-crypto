import Proofs.BlsFp6MulVEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp6MulV.ARM64.bls_fp6_mul_v.equal,
    ``Crypto.BlsFp6MulV.X86_64.bls_fp6_mul_v.equal,
    ``Crypto.BlsFp6MulV.RISCV64.bls_fp6_mul_v.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
