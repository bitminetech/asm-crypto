import Proofs.BlsFpCanonical.ARMAmbient
import Proofs.BlsFpCanonical.RISCVAmbient
import Proofs.BlsFpCanonical.X86StandardAmbient
import Proofs.BlsFpCanonical.X86ADXAmbient
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpCanonical.ARM64.StandardCall.Ambient.bls_fp_canonical_standard.requirements :=
  Crypto.BlsFpCanonical.ARM64.StandardCall.Ambient.bls_fp_canonical_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpCanonical.RISCV64.StandardCall.Ambient.bls_fp_canonical_standard.requirements :=
  Crypto.BlsFpCanonical.RISCV64.StandardCall.Ambient.bls_fp_canonical_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpCanonical.X86_64.StandardCall.Ambient.bls_fp_canonical_standard.requirements :=
  Crypto.BlsFpCanonical.X86_64.StandardCall.Ambient.bls_fp_canonical_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpCanonical.X86_64.ADX.Ambient.bls_fp_canonical_standard.requirements :=
  Crypto.BlsFpCanonical.X86_64.ADX.Ambient.bls_fp_canonical_standard.equal

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpCanonical.ARM64.StandardCall.Ambient.bls_fp_canonical_standard.equal,
    ``Crypto.BlsFpCanonical.RISCV64.StandardCall.Ambient.bls_fp_canonical_standard.equal,
    ``Crypto.BlsFpCanonical.X86_64.StandardCall.Ambient.bls_fp_canonical_standard.equal,
    ``Crypto.BlsFpCanonical.X86_64.ADX.Ambient.bls_fp_canonical_standard.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
