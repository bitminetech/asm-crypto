import Proofs.BlsFp2AddCompatEqual
import Proofs.BlsFp2AddStandard.EthLibAdapter
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2AddCompat.ARM64.bls_fp2_add.equal,
    ``Crypto.BlsFp2AddCompat.X86_64.bls_fp2_add.equal,
    ``Crypto.BlsFp2AddCompat.RISCV64.bls_fp2_add.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  let bridge := ``Crypto.BlsFp2AddStandard.ethlib_agreement
  let deps ← collectAxioms bridge
  let forbidden := deps.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Forbidden axioms in {bridge}: {forbidden}"
  logInfo m!"ETHLIB PASS {bridge}: {deps}"
