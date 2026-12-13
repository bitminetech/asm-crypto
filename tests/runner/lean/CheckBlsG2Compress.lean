import Proofs.BlsG2CompressEqual
import Proofs.BlsG2Compress.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG2Compress.ARM64.bls_g2_compress.equal,
    ``Crypto.BlsG2Compress.X86_64.bls_g2_compress.equal,
    ``Crypto.BlsG2Compress.X86_64.ADX.bls_g2_compress.equal,
    ``Crypto.BlsG2Compress.RISCV64.bls_g2_compress.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    unless axioms.size == allowed.size && axioms.all allowed.contains do
      throwError "{name}: axiom profile differs: {axioms}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsG2Compress.SailClaimAudit.check names[3]!
  for name in #[``Crypto.BlsG2Compress.ARM64.scheduled_fpcr,
      ``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "{name}: unapproved axioms in FPCR frame: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
