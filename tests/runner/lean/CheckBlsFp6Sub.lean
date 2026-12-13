import Proofs.BlsFp6SubStandardEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp6SubStandard.ARM64.bls_fp6_sub.equal,
    ``Crypto.BlsFp6SubStandard.X86_64.bls_fp6_sub.baseline,
    ``Crypto.BlsFp6SubStandard.X86_64.bls_fp6_sub.accelerated,
    ``Crypto.BlsFp6SubStandard.RISCV64.bls_fp6_sub.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
