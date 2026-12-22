import Proofs.Secp256k1Sign.HeaderPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.repeat_bytes,
    ``Crypto.Secp256k1.Sign.seed_header_state,
    ``Crypto.Secp256k1.Sign.seed_header_perm,
    ``Crypto.Secp256k1.Sign.seed_header_zero,
    ``Crypto.Secp256k1.Sign.seed_header_outside,
    ``Crypto.Secp256k1.Sign.ARM64.init_header_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.init_header_effect,
    ``Crypto.Secp256k1.Sign.ARM64.init_header_public,
    ``Crypto.Secp256k1.Sign.X86_64.init_header_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.init_header_effect,
    ``Crypto.Secp256k1.Sign.X86_64.init_header_public,
    ``Crypto.Secp256k1.Sign.RISCV64.init_header_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.init_header_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.init_header_public]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
