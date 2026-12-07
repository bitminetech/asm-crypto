import Proofs.P256PointAddEqual
import Proofs.P256PointAdd.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.P256.PointAdd.ARM64.p256_point_add.equal,
    ``Crypto.P256.PointAdd.X86_64.p256_point_add.equal,
    ``Crypto.P256.PointAdd.RISCV64.p256_point_add.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.P256.PointAdd.SailClaimAudit.check names[2]!
