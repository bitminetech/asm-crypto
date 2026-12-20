import Proofs.BlsFp2MulNrCompatEqual
import Proofs.BlsFp2MulNrStandard.EthLibAdapter
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2MulNrCompat.ARM64.bls_fp2_mul_nr.equal,
    ``Crypto.BlsFp2MulNrCompat.X86_64.bls_fp2_mul_nr.equal,
    ``Crypto.BlsFp2MulNrCompat.RISCV64.bls_fp2_mul_nr.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  let bridge := ``Crypto.BlsFp2MulNrStandard.ethlib_agreement
  let deps ← collectAxioms bridge
  let forbidden := deps.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Forbidden axioms in {bridge}: {forbidden}"
  logInfo m!"ETHLIB PASS {bridge}: {deps}"
