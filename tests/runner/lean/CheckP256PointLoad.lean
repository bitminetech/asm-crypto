import Proofs.P256PointLoadEqual
import Proofs.P256PointLoad.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.P256.PointLoad.ARM64.p256_point_load.equal,
    ``Crypto.P256.PointLoad.X86_64.p256_point_load.equal,
    ``Crypto.P256.PointLoad.RISCV64.p256_point_load.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.P256.PointLoad.SailClaimAudit.check names[2]!
  let fpcr := ``Crypto.P256.PointLoad.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
