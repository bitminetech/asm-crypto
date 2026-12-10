import Proofs.BlsFpPowStandardEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpPow.ARM64.Standard.Ambient.bls_fp_pow.equal,
    ``Crypto.BlsFpPow.RISCV64.Standard.Ambient.bls_fp_pow.equal,
    ``Crypto.BlsFpPow.X86_64.Standard.Ambient.Baseline.bls_fp_pow.equal,
    ``Crypto.BlsFpPow.X86_64.Standard.Ambient.Accelerated.bls_fp_pow.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
