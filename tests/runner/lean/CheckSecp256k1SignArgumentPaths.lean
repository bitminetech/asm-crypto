import Proofs.Secp256k1Sign.ArgumentPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.cell_separation,
    ``Crypto.Secp256k1.Sign.scalar_layout,
    ``Crypto.Secp256k1.Sign.ARM64.blocks_checked,
    ``Crypto.Secp256k1.Sign.ARM64.block_checked,
    ``Crypto.Secp256k1.Sign.ARM64.args_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.args_effect,
    ``Crypto.Secp256k1.Sign.ARM64.args_public,
    ``Crypto.Secp256k1.Sign.ARM64.args_replay,
    ``Crypto.Secp256k1.Sign.X86_64.blocks_checked,
    ``Crypto.Secp256k1.Sign.X86_64.block_checked,
    ``Crypto.Secp256k1.Sign.X86_64.args_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.args_effect,
    ``Crypto.Secp256k1.Sign.X86_64.args_public,
    ``Crypto.Secp256k1.Sign.X86_64.args_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.blocks_checked,
    ``Crypto.Secp256k1.Sign.RISCV64.block_checked,
    ``Crypto.Secp256k1.Sign.RISCV64.args_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.args_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.args_public,
    ``Crypto.Secp256k1.Sign.RISCV64.args_replay,
    ``Crypto.Secp256k1.Sign.ARM64.mark_checked]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
