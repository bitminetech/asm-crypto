import Proofs.BlsFp12FrobeniusEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp12Frobenius.ARM64.Ambient.bls_fp12_frobenius.equal,
    ``Crypto.BlsFp12Frobenius.X86_64.Ambient.bls_fp12_frobenius.equal,
    ``Crypto.BlsFp12Frobenius.X86_64.ADX.Ambient.bls_fp12_frobenius.equal,
    ``Crypto.BlsFp12Frobenius.RISCV64.Ambient.bls_fp12_frobenius.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: [{String.intercalate ", " (axioms.toList.map toString)}]"
  Crypto.SailClaimAudit.checkRegistered names 1
  let fpcr := ``Crypto.BlsFp12Frobenius.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
