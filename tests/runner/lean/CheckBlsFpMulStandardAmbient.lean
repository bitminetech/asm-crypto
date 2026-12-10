import Proofs.BlsFpMulStandardEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpMul.ARM64.StandardCall.Ambient.bls_fp_mul_standard.equal,
    ``Crypto.BlsFpMul.RISCV64.StandardCall.Ambient.bls_fp_mul_standard.equal,
    ``Crypto.BlsFpMul.X86_64.StandardCall.Ambient.bls_fp_mul_standard.equal,
    ``Crypto.BlsFpMul.X86_64.ADX.Ambient.bls_fp_mul_standard.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
