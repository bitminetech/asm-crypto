import Proofs.BlsG2CompressEqual
import Proofs.BlsG2Compress.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG2Compress.ARM64.bls_g2_compress.equal,
    ``Crypto.BlsG2Compress.X86_64.bls_g2_compress.equal,
    ``Crypto.BlsG2Compress.RISCV64.bls_g2_compress.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsG2Compress.SailClaimAudit.check names[2]!
