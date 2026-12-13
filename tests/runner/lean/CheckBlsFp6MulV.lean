import Proofs.BlsFp6MulVStandardEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp6MulVStandard.ARM64.bls_fp6_mul_v.equal,
    ``Crypto.BlsFp6MulVStandard.X86_64.bls_fp6_mul_v.baseline,
    ``Crypto.BlsFp6MulVStandard.X86_64.bls_fp6_mul_v.accelerated,
    ``Crypto.BlsFp6MulVStandard.RISCV64.bls_fp6_mul_v.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  let fpcr := ``Crypto.BlsFp6MulVStandard.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
