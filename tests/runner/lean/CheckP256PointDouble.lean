import Proofs.P256PointDoubleEqual
import Proofs.P256PointDouble.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.P256.PointDouble.ARM64.p256_point_double.equal,
    ``Crypto.P256.PointDouble.X86_64.p256_point_double.equal,
    ``Crypto.P256.PointDouble.RISCV64.p256_point_double.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.P256.PointDouble.SailClaimAudit.check names[2]!
