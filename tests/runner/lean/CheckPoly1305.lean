import Proofs.Poly1305
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Poly1305.ARM64.poly1305_mac.equal,
    ``Crypto.Poly1305.ARM64.poly1305_init.equal,
    ``Crypto.Poly1305.ARM64.poly1305_blocks.equal,
    ``Crypto.Poly1305.ARM64.poly1305_emit.equal,
    ``Crypto.Poly1305.X86_64.poly1305_mac.equal,
    ``Crypto.Poly1305.X86_64.poly1305_init.equal,
    ``Crypto.Poly1305.X86_64.poly1305_blocks.equal,
    ``Crypto.Poly1305.X86_64.poly1305_emit.equal,
    ``Crypto.Poly1305.RISCV64.poly1305_mac.equal,
    ``Crypto.Poly1305.RISCV64.poly1305_init.equal,
    ``Crypto.Poly1305.RISCV64.poly1305_blocks.equal,
    ``Crypto.Poly1305.RISCV64.poly1305_emit.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun dependency => !allowed.contains dependency
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 4
