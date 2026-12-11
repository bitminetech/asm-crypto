import Proofs.BlsG1CompressEqual
import Proofs.BlsG1Compress.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG1Compress.ARM64.bls_g1_compress.equal,
    ``Crypto.BlsG1Compress.X86_64.bls_g1_compress.equal,
    ``Crypto.BlsG1Compress.X86_64.ADX.bls_g1_compress.equal,
    ``Crypto.BlsG1Compress.RISCV64.bls_g1_compress.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsG1Compress.SailClaimAudit.check names[3]!
