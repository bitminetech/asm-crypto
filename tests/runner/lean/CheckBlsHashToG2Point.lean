import Proofs.BlsHashToG2PointEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsHashToG2Point.ARM64.bls_hash_to_g2_point.equal,
    ``Crypto.BlsHashToG2Point.X86_64.bls_hash_to_g2_point.equal,
    ``Crypto.BlsHashToG2Point.X86_64.ADX.bls_hash_to_g2_point.equal,
    ``Crypto.BlsHashToG2Point.RISCV64.bls_hash_to_g2_point.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  for name in #[``Crypto.BlsHashToG2Point.ARM64.Stages.Serial.realize,
      ``Crypto.BlsXmd.ARM64.Schedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
