import Proofs.BlsFpFromBytes64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpFromBytes64.ARM64.bls_fp_from_bytes64.equal,
    ``Crypto.BlsFpFromBytes64.X86_64.bls_fp_from_bytes64.equal,
    ``Crypto.BlsFpFromBytes64.X86_64.ADX.bls_fp_from_bytes64.equal,
    ``Crypto.BlsFpFromBytes64.RISCV64.bls_fp_from_bytes64.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
