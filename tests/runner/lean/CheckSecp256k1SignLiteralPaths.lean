import Proofs.Secp256k1Sign.LiteralPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.put_one,
    ``Crypto.Secp256k1.Sign.Relocated.limbs,
    ``Crypto.Secp256k1.Sign.ARM64.literal_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.literal_effect,
    ``Crypto.Secp256k1.Sign.ARM64.literal_public,
    ``Crypto.Secp256k1.Sign.ARM64.LiteralLoaded.relocated,
    ``Crypto.Secp256k1.Sign.X86_64.literal_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.literal_effect,
    ``Crypto.Secp256k1.Sign.X86_64.literal_public,
    ``Crypto.Secp256k1.Sign.X86_64.LiteralLoaded.relocated,
    ``Crypto.Secp256k1.Sign.RISCV64.literal_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.literal_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.literal_public,
    ``Crypto.Secp256k1.Sign.RISCV64.LiteralLoaded.relocated]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
