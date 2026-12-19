import Proofs.Secp256k1Sign.ExitPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.draw_bounded,
    ``Crypto.Secp256k1.Sign.Slots.Bounded.merge,
    ``Crypto.Secp256k1.Sign.rounds_bounded,
    ``Crypto.Secp256k1.Sign.complement_value,
    ``Crypto.Secp256k1.Sign.lowWords_value,
    ``Crypto.Secp256k1.Sign.exit_result,
    ``Crypto.Secp256k1.Sign.exit_public,
    ``Crypto.Secp256k1.Sign.ARM64.exit_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.exhaustion_effect,
    ``Crypto.Secp256k1.Sign.ARM64.fetch_effect,
    ``Crypto.Secp256k1.Sign.ARM64.overflow_effect,
    ``Crypto.Secp256k1.Sign.ARM64.recovery_effect,
    ``Crypto.Secp256k1.Sign.ARM64.exhaustion_public,
    ``Crypto.Secp256k1.Sign.ARM64.fetch_public,
    ``Crypto.Secp256k1.Sign.ARM64.recovery_public,
    ``Crypto.Secp256k1.Sign.ARM64.low_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.low_effect,
    ``Crypto.Secp256k1.Sign.ARM64.low_public,
    ``Crypto.Secp256k1.Sign.X86_64.exit_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.exhaustion_effect,
    ``Crypto.Secp256k1.Sign.X86_64.fetch_effect,
    ``Crypto.Secp256k1.Sign.X86_64.overflow_effect,
    ``Crypto.Secp256k1.Sign.X86_64.recovery_effect,
    ``Crypto.Secp256k1.Sign.X86_64.exhaustion_public,
    ``Crypto.Secp256k1.Sign.X86_64.fetch_public,
    ``Crypto.Secp256k1.Sign.X86_64.recovery_public,
    ``Crypto.Secp256k1.Sign.X86_64.low_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.low_effect,
    ``Crypto.Secp256k1.Sign.X86_64.low_public,
    ``Crypto.Secp256k1.Sign.RISCV64.exit_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.exhaustion_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.fetch_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.overflow_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.recovery_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.exhaustion_public,
    ``Crypto.Secp256k1.Sign.RISCV64.fetch_public,
    ``Crypto.Secp256k1.Sign.RISCV64.recovery_public,
    ``Crypto.Secp256k1.Sign.RISCV64.low_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.low_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.low_public,
    ``Crypto.Secp256k1.Sign.RISCV64.half_value,
    ``Crypto.Secp256k1.Sign.RISCV64.above_correct]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
