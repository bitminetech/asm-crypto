import Proofs.BlsFp2AddStandardEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2AddStandard.ARM64.bls_fp2_add.equal,
    ``Crypto.BlsFp2AddStandard.X86_64.bls_fp2_add.baseline,
    ``Crypto.BlsFp2AddStandard.X86_64.bls_fp2_add.accelerated,
    ``Crypto.BlsFp2AddStandard.RISCV64.bls_fp2_add.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
