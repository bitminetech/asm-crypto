import Proofs.BlsG1InSubgroupEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.BlsG1InSubgroup.ARM64.bls_g1_in_subgroup.equal,
    ``Crypto.BlsG1InSubgroup.RISCV64.bls_g1_in_subgroup.equal,
    ``Crypto.BlsG1InSubgroup.X86_64.bls_g1_in_subgroup.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsG1InSubgroup.RISCV64.bls_g1_in_subgroup.equal
