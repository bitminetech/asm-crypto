import Proofs.BlsFp2MulFpStandardEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2MulFpStandard.ARM64.bls_fp2_mul_fp.equal,
    ``Crypto.BlsFp2MulFpStandard.X86_64.bls_fp2_mul_fp.baseline,
    ``Crypto.BlsFp2MulFpStandard.X86_64.bls_fp2_mul_fp.accelerated,
    ``Crypto.BlsFp2MulFpStandard.RISCV64.bls_fp2_mul_fp.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
