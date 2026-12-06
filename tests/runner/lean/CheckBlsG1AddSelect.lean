import Proofs.BlsG1AddSelectEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG1AddSelect.ARM64.bls_g1_add_select.equal,
    ``Crypto.BlsG1AddSelect.X86_64.bls_g1_add_select.equal,
    ``Crypto.BlsG1AddSelect.RISCV64.bls_g1_add_select.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
