import Proofs.BlsG1MulEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.BlsG1Mul.ARM64.Standard.ambient.equal,
    ``Crypto.BlsG1Mul.Standard.RISCV64.ambient.equal,
    ``Crypto.BlsG1Mul.Standard.X86_64.ambient.equal,
    ``Crypto.BlsG1Mul.Standard.X86_64.ADX.ambient.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsG1Mul.Standard.RISCV64.ambient.equal
