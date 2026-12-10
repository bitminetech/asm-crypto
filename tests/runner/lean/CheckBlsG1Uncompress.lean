import Proofs.BlsG1UncompressEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.BlsG1Uncompress.ARM64.image.equal,
    ``Crypto.BlsG1Uncompress.RISCV64.image.equal,
    ``Crypto.BlsG1Uncompress.X86_64.image.equal,
    ``Crypto.BlsG1Uncompress.X86_64.ADX.image.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsG1Uncompress.RISCV64.image.equal
