import Proofs.BlsSkToPk.ARMFPCR
import Proofs.BlsSkToPkEqual
import Proofs.BlsSkToPk.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsSkToPk.ARM64.bls_sk_to_pk.equal,
    ``Crypto.BlsSkToPk.X86_64.bls_sk_to_pk.equal,
    ``Crypto.BlsSkToPk.X86_64.ADX.bls_sk_to_pk.equal,
    ``Crypto.BlsSkToPk.RISCV64.bls_sk_to_pk.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsSkToPk.SailClaimAudit.check names[3]!

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.BlsSkToPk.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.BlsSkToPk.ARM64.referenceWithFPCR,
                ``Crypto.BlsSkToPk.ARM64.pairedWithFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
