import Proofs.BlsFastAggregateVerifyCachedEqual
import Lean.Util.CollectAxioms
import Proofs.BlsFastAggregateVerifyCached.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFastAggregateVerifyCached.ARM64.bls_fast_aggregate_verify_cached.equal,
    ``Crypto.BlsFastAggregateVerifyCached.X86_64.bls_fast_aggregate_verify_cached.equal,
    ``Crypto.BlsFastAggregateVerifyCached.X86_64.ADX.bls_fast_aggregate_verify_cached.equal,
    ``Crypto.BlsFastAggregateVerifyCached.RISCV64.bls_fast_aggregate_verify_cached.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {toString axioms.toList}"
  Crypto.BlsFastAggregateVerifyCached.SailClaimAudit.check ``Crypto.BlsFastAggregateVerifyCached.RISCV64.bls_fast_aggregate_verify_cached.equal
  for name in #[``Crypto.BlsFastAggregateVerifyCached.ARM64.Stages.Call.realize,
      ``Crypto.BlsXmd.ARM64.Schedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"FPCR FRAME PASS {name}: {toString axioms.toList}"
