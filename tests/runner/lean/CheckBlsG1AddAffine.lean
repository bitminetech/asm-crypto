import Proofs.BlsG1AddAffineEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG1AddAffine.ARM64.Ambient.bls_g1_add_affine.equal,
    ``Crypto.BlsG1AddAffine.X86_64.Ambient.bls_g1_add_affine.equal,
    ``Crypto.BlsG1AddAffine.X86_64.ADX.Ambient.bls_g1_add_affine.equal,
    ``Crypto.BlsG1AddAffine.RISCV64.Ambient.bls_g1_add_affine.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  let fpcr := ``Crypto.BlsG1AddAffine.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
