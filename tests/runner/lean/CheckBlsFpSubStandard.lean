import Proofs.BlsFpSub.ARMStandardEqual
import Proofs.BlsFpSub.X86StandardEqual
import Proofs.BlsFpSub.RISCVStandardEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal
    Crypto.BlsFpSub.ARM64.Standard.bls_fp_sub_standard.requirements :=
  Crypto.BlsFpSub.ARM64.Standard.bls_fp_sub_standard.equal
example : Crypto.Baseline.Stateless.Equal
    Crypto.BlsFpSub.X86_64.Standard.bls_fp_sub_standard.requirements :=
  Crypto.BlsFpSub.X86_64.Standard.bls_fp_sub_standard.equal
example : Crypto.Baseline.Stateless.Equal
    Crypto.BlsFpSub.RISCV64.Standard.bls_fp_sub_standard.requirements :=
  Crypto.BlsFpSub.RISCV64.Standard.bls_fp_sub_standard.equal

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpSub.ARM64.Standard.bls_fp_sub_standard.equal,
    ``Crypto.BlsFpSub.X86_64.Standard.bls_fp_sub_standard.equal,
    ``Crypto.BlsFpSub.RISCV64.Standard.bls_fp_sub_standard.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
