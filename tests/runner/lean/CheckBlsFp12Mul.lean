import Proofs.BlsFp12MulStandardEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp12MulStandard.ARM64.Ambient.bls_fp12_mul.equal,
    ``Crypto.BlsFp12MulStandard.X86_64.Ambient.bls_fp12_mul.equal,
    ``Crypto.BlsFp12MulStandard.X86_64.ADX.Ambient.bls_fp12_mul.equal,
    ``Crypto.BlsFp12MulStandard.RISCV64.Ambient.bls_fp12_mul.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  let fpcr := ``Crypto.BlsFp12MulStandard.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
