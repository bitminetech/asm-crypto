import Proofs.Secp256k1Sign.Staging
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.store_limbs,
    ``Crypto.Secp256k1.Sign.store_operand,
    ``Crypto.Secp256k1.Sign.ARM64.point_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.point_effect_args,
    ``Crypto.Secp256k1.Sign.ARM64.point_args_public,
    ``Crypto.Secp256k1.Sign.ARM64.point_args_replay,
    ``Crypto.Secp256k1.Sign.ARM64.store_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.store_effect,
    ``Crypto.Secp256k1.Sign.ARM64.store_public,
    ``Crypto.Secp256k1.Sign.ARM64.draw_effect,
    ``Crypto.Secp256k1.Sign.ARM64.stage_effect,
    ``Crypto.Secp256k1.Sign.ARM64.stage_replay,
    ``Crypto.Secp256k1.Sign.ARM64.stage_public,
    ``Crypto.Secp256k1.Sign.X86_64.point_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.point_effect_args,
    ``Crypto.Secp256k1.Sign.X86_64.point_args_public,
    ``Crypto.Secp256k1.Sign.X86_64.point_args_replay,
    ``Crypto.Secp256k1.Sign.X86_64.store_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.store_effect,
    ``Crypto.Secp256k1.Sign.X86_64.store_public,
    ``Crypto.Secp256k1.Sign.X86_64.draw_effect,
    ``Crypto.Secp256k1.Sign.X86_64.stage_effect,
    ``Crypto.Secp256k1.Sign.X86_64.stage_replay,
    ``Crypto.Secp256k1.Sign.X86_64.stage_public,
    ``Crypto.Secp256k1.Sign.RISCV64.point_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.point_effect_args,
    ``Crypto.Secp256k1.Sign.RISCV64.point_args_public,
    ``Crypto.Secp256k1.Sign.RISCV64.point_args_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.store_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.store_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.store_public,
    ``Crypto.Secp256k1.Sign.RISCV64.draw_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.stage_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.stage_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.stage_public,
    ``Crypto.Secp256k1.Sign.X86_64.store_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.store_grants]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
