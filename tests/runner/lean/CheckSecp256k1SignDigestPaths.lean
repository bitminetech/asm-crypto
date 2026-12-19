import Proofs.Secp256k1Sign.DigestPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.seed_scalars,
    ``Crypto.Secp256k1.Sign.digest_kept,
    ``Crypto.Secp256k1.Sign.Stored.digest,
    ``Crypto.Secp256k1.Sign.ARM64.digest_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.digest_effect,
    ``Crypto.Secp256k1.Sign.ARM64.digest_replay,
    ``Crypto.Secp256k1.Sign.ARM64.digest_public,
    ``Crypto.Secp256k1.Sign.ARM64.private_store_replay,
    ``Crypto.Secp256k1.Sign.ARM64.scalar_setup_effect,
    ``Crypto.Secp256k1.Sign.X86_64.digest_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.digest_effect,
    ``Crypto.Secp256k1.Sign.X86_64.digest_replay,
    ``Crypto.Secp256k1.Sign.X86_64.digest_public,
    ``Crypto.Secp256k1.Sign.X86_64.private_store_replay,
    ``Crypto.Secp256k1.Sign.X86_64.scalar_setup_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.digest_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.digest_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.digest_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.digest_public,
    ``Crypto.Secp256k1.Sign.RISCV64.private_store_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.scalar_setup_effect]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
