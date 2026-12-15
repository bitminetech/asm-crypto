import Proofs.BlsAggregateKeys.ARMFPCR
import Proofs.BlsAggregateKeysEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.BlsAggregateKeys.ARM64.bls_aggregate_keys.equal,
    ``Crypto.BlsAggregateKeys.RISCV64.bls_aggregate_keys.equal,
    ``Crypto.BlsAggregateKeys.X86_64.bls_aggregate_keys.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsAggregateKeys.RISCV64.bls_aggregate_keys.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.BlsAggregateKeys.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.BlsAggregateKeys.ARM64.referenceWithFPCR,
                ``Crypto.BlsAggregateKeys.ARM64.pairedWithFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsAggregateKeys.RISCV64.serial
  let axioms ← collectAxioms name
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
    throwError "Forbidden RV64 serial frame axioms in {name}: {axioms}"
  logInfo m!"SERIAL FRAME PASS {name}: {axioms}"
