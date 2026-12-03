import Proofs.RISCV64
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

example : Crypto.Baseline.Stateless.Equal Crypto.RISCV64.modeledRequirements :=
  Crypto.RISCV64.modeled_baseline

open Lean Elab Command in
run_cmd do
  let names := #[``Crypto.RISCV64.modeled_baseline, ``Crypto.RISCV64.complete_layout,
    ``Crypto.RISCV64.jumpTargets_are_boundaries, ``Crypto.RISCV64.SailPort.hartStep,
    ``Crypto.RISCV64.SailPort.active_of_retirement, ``Crypto.RISCV64.SailPort.hartStep_retired_inhibited,
    ``Crypto.RISCV64.SailPort.fetch_RAM, ``Crypto.RISCV64.SailPort.sha256_sail_entry,
    ``Crypto.RISCV64.SailPort.sha256_sail_call, ``Crypto.RISCV64.SailPort.sha256_sail_scheduled]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun dependency => !allowed.contains dependency
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.RISCV64.modeled_baseline
