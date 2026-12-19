import Proofs.Secp256k1Sign.Code
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.linux_layout,
    ``Crypto.Secp256k1.Sign.ARM64.windows_layout,
    ``Crypto.Secp256k1.Sign.ARM64.macos_layout,
    ``Crypto.Secp256k1.Sign.X86_64.linux_layout,
    ``Crypto.Secp256k1.Sign.X86_64.windows_layout,
    ``Crypto.Secp256k1.Sign.X86_64.macos_layout,
    ``Crypto.Secp256k1.Sign.RISCV64.linked_layout,
    ``Crypto.Secp256k1.Verify.ARM64.linked_layout,
    ``Crypto.Secp256k1.Verify.X86_64.linked_layout,
    ``Crypto.Secp256k1.Verify.RISCV64.linked_layout]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
