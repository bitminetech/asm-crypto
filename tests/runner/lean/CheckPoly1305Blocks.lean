import Proofs.Poly1305Blocks
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Poly1305.ARM64.poly1305_blocks.equal,
    ``Crypto.Poly1305.X86_64.poly1305_blocks.equal,
    ``Crypto.Poly1305.RISCV64.poly1305_blocks.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    unless axioms.size == allowed.size && axioms.all allowed.contains do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
