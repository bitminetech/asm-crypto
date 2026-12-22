import Proofs.Secp256k1Sign.SeedBlocks
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.one_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.one_effect,
    ``Crypto.Secp256k1.Sign.ARM64.one_public,
    ``Crypto.Secp256k1.Sign.ARM64.pad_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.pad_effect,
    ``Crypto.Secp256k1.Sign.ARM64.pad_public,
    ``Crypto.Secp256k1.Sign.ARM64.seed_block_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.seed_block_replay,
    ``Crypto.Secp256k1.Sign.X86_64.one_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.one_effect,
    ``Crypto.Secp256k1.Sign.X86_64.one_public,
    ``Crypto.Secp256k1.Sign.X86_64.pad_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.pad_effect,
    ``Crypto.Secp256k1.Sign.X86_64.pad_public,
    ``Crypto.Secp256k1.Sign.X86_64.seed_block_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.seed_block_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.one_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.one_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.one_public,
    ``Crypto.Secp256k1.Sign.RISCV64.pad_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.pad_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.pad_public,
    ``Crypto.Secp256k1.Sign.RISCV64.seed_block_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.seed_block_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.constants_block_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.constants_block_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.erase_block_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.erase_block_replay]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
