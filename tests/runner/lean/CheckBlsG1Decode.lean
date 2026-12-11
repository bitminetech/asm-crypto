import Proofs.BlsG1DecodeEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.BlsG1Decode.ARM64.bls_g1_decode.equal,
    ``Crypto.BlsG1Decode.RISCV64.bls_g1_decode.equal,
    ``Crypto.BlsG1Decode.X86_64.bls_g1_decode.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsG1Decode.RISCV64.bls_g1_decode.equal
