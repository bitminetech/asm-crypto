import Proofs.BlsFpCanonicalEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpCanonical.ARM64.bls_fp_canonical.equal,
    ``Crypto.BlsFpCanonical.X86_64.bls_fp_canonical.equal,
    ``Crypto.BlsFpCanonical.RISCV64.bls_fp_canonical.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
