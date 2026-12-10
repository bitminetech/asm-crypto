import Proofs.BlsFpSqrtEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpSqrt.ARM64.Standard.Ambient.bls_fp_sqrt.equal,
    ``Crypto.BlsFpSqrt.RISCV64.Standard.Ambient.bls_fp_sqrt.equal,
    ``Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Baseline.bls_fp_sqrt.equal,
    ``Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Accelerated.bls_fp_sqrt.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsFpSqrt.RISCV64.Standard.Ambient.bls_fp_sqrt.equal
