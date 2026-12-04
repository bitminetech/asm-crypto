import Proofs.KzgBitReversalEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.KzgBitReversal.ARM64.kzg_bit_reversal.equal,
    ``Crypto.KzgBitReversal.X86_64.kzg_bit_reversal.equal,
    ``Crypto.KzgBitReversal.RISCV64.kzg_bit_reversal.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
