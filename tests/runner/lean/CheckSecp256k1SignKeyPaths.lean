import Proofs.Secp256k1Sign.KeyPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.seed_bytes,
    ``Crypto.Secp256k1.Sign.stream32_eq,
    ``Crypto.Secp256k1.Sign.relocate_words,
    ``Crypto.Secp256k1.Sign.ARM64.key_copy_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.key_copy_effect,
    ``Crypto.Secp256k1.Sign.ARM64.key_copy_public,
    ``Crypto.Secp256k1.Sign.X86_64.key_copy_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.key_copy_effect,
    ``Crypto.Secp256k1.Sign.X86_64.key_copy_public,
    ``Crypto.Secp256k1.Sign.RISCV64.key_copy_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.key_copy_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.key_copy_public,
    ``Crypto.Secp256k1.Sign.RISCV64.key_step,
    ``Crypto.Secp256k1.Sign.RISCV64.key_step_public,
    ``Crypto.Secp256k1.Sign.RISCV64.key_prefix,
    ``Crypto.Secp256k1.Sign.RISCV64.key_replay]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
