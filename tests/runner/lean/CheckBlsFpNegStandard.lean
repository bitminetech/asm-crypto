import Proofs.BlsFpNeg.ARM64StandardEqual
import Proofs.BlsFpNeg.X86StandardEqual
import Proofs.BlsFpNeg.RISCV64StandardEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal
    Crypto.BlsFpNeg.ARM64.Standard.Actual.bls_fp_neg.requirements :=
  Crypto.BlsFpNeg.ARM64.Standard.Actual.bls_fp_neg.equal
example : Crypto.Baseline.Stateless.Equal
    Crypto.BlsFpNeg.X86_64.Standard.ActualRules.bls_fp_neg.requirements :=
  Crypto.BlsFpNeg.X86_64.Standard.ActualRules.bls_fp_neg.equal
example : Crypto.Baseline.Stateless.Equal
    Crypto.BlsFpNeg.RISCV64.Standard.Actual.bls_fp_neg.requirements :=
  Crypto.BlsFpNeg.RISCV64.Standard.Actual.bls_fp_neg.equal

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpNeg.ARM64.Standard.Actual.bls_fp_neg.equal,
    ``Crypto.BlsFpNeg.X86_64.Standard.ActualRules.bls_fp_neg.equal,
    ``Crypto.BlsFpNeg.RISCV64.Standard.Actual.bls_fp_neg.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
