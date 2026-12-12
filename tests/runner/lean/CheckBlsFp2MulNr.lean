import Proofs.BlsFp2MulNrStandardEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2MulNrStandard.ARM64.bls_fp2_mul_nr.equal,
    ``Crypto.BlsFp2MulNrStandard.X86_64.bls_fp2_mul_nr.baseline,
    ``Crypto.BlsFp2MulNrStandard.X86_64.bls_fp2_mul_nr.accelerated,
    ``Crypto.BlsFp2MulNrStandard.RISCV64.bls_fp2_mul_nr.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
