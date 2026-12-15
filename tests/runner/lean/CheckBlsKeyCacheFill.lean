import Proofs.BlsKeyCacheFill.ARMFPCR
import Proofs.BlsKeyCacheFillEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.BlsKeyCacheFill.ARM64.bls_key_cache_fill.equal,
    ``Crypto.BlsKeyCacheFill.RISCV64.bls_key_cache_fill.equal,
    ``Crypto.BlsKeyCacheFill.X86_64.bls_key_cache_fill.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.check ``Crypto.BlsKeyCacheFill.RISCV64.bls_key_cache_fill.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.BlsKeyCacheFill.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.BlsKeyCacheFill.ARM64.referenceWithFPCR,
                ``Crypto.BlsKeyCacheFill.ARM64.pairedWithFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsKeyCacheFill.RISCV64.serial
  let axioms ← collectAxioms name
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
    throwError "Forbidden RV64 serial frame axioms in {name}: {axioms}"
  logInfo m!"SERIAL FRAME PASS {name}: {axioms}"
