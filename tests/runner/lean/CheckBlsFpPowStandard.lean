import Proofs.BlsFpPow.ARMStandardScheduledValue
import Proofs.BlsFpPow.RISCVStandardEqual
import Proofs.BlsFpPow.X86StandardEqual
import Proofs.BlsFpPow.X86ADXEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpPow.ARM64.Standard.bls_fp_pow.requirements :=
  Crypto.BlsFpPow.ARM64.Standard.bls_fp_pow.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpPow.RISCV64.Standard.bls_fp_pow.requirements :=
  Crypto.BlsFpPow.RISCV64.Standard.bls_fp_pow.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpPow.X86_64.Standard.StandardCall.bls_fp_pow.requirements :=
  Crypto.BlsFpPow.X86_64.Standard.StandardCall.bls_fp_pow.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpPow.X86_64.Standard.ADX.bls_fp_pow.requirements :=
  Crypto.BlsFpPow.X86_64.Standard.ADX.bls_fp_pow.equal

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpPow.ARM64.Standard.bls_fp_pow.equal,
    ``Crypto.BlsFpPow.RISCV64.Standard.bls_fp_pow.equal,
    ``Crypto.BlsFpPow.X86_64.Standard.StandardCall.bls_fp_pow.equal,
    ``Crypto.BlsFpPow.X86_64.Standard.ADX.bls_fp_pow.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
