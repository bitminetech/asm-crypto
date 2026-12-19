import Proofs.Secp256k1Sign.Round
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.reduceOrder_value,
    ``Crypto.Secp256k1.Sign.reduceOrder_zero,
    ``Crypto.Secp256k1.Sign.nonzero_value,
    ``Crypto.Secp256k1.Sign.eligible_draw,
    ``Crypto.Secp256k1.Sign.pick_bits,
    ``Crypto.Secp256k1.Sign.pick_draw,
    ``Crypto.Secp256k1.Sign.Copy.fresh,
    ``Crypto.Secp256k1.Sign.Copy.next,
    ``Crypto.Secp256k1.Sign.Copy.complete,
    ``Crypto.Secp256k1.Sign.Copy.outside,
    ``Crypto.Secp256k1.Sign.Copy.trace_eq,
    ``Crypto.Secp256k1.Sign.ARM64.reduction_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.reduction_effect,
    ``Crypto.Secp256k1.Sign.ARM64.reduction_public,
    ``Crypto.Secp256k1.Sign.ARM64.decoded_hash,
    ``Crypto.Secp256k1.Sign.ARM64.pick_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.qualify_effect,
    ``Crypto.Secp256k1.Sign.ARM64.pick_effect,
    ``Crypto.Secp256k1.Sign.ARM64.pick_public,
    ``Crypto.Secp256k1.Sign.ARM64.copy_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.copy_step,
    ``Crypto.Secp256k1.Sign.ARM64.copy_step_public,
    ``Crypto.Secp256k1.Sign.ARM64.copy_prefix,
    ``Crypto.Secp256k1.Sign.ARM64.copy_complete,
    ``Crypto.Secp256k1.Sign.ARM64.copy_public,
    ``Crypto.Secp256k1.Sign.X86_64.reduction_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.reduction_effect,
    ``Crypto.Secp256k1.Sign.X86_64.reduction_public,
    ``Crypto.Secp256k1.Sign.X86_64.decoded_hash,
    ``Crypto.Secp256k1.Sign.X86_64.pick_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.qualify_effect,
    ``Crypto.Secp256k1.Sign.X86_64.pick_effect,
    ``Crypto.Secp256k1.Sign.X86_64.pick_public,
    ``Crypto.Secp256k1.Sign.X86_64.copy_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.copy_step,
    ``Crypto.Secp256k1.Sign.X86_64.copy_step_public,
    ``Crypto.Secp256k1.Sign.X86_64.copy_prefix,
    ``Crypto.Secp256k1.Sign.X86_64.copy_complete,
    ``Crypto.Secp256k1.Sign.X86_64.copy_public,
    ``Crypto.Secp256k1.Sign.RISCV64.reduction_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.reduction_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.reduction_public,
    ``Crypto.Secp256k1.Sign.RISCV64.decoded_hash,
    ``Crypto.Secp256k1.Sign.RISCV64.pick_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.qualify_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.pick_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.pick_public,
    ``Crypto.Secp256k1.Sign.RISCV64.copy_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.copy_step,
    ``Crypto.Secp256k1.Sign.RISCV64.copy_step_public,
    ``Crypto.Secp256k1.Sign.RISCV64.copy_prefix,
    ``Crypto.Secp256k1.Sign.RISCV64.copy_complete,
    ``Crypto.Secp256k1.Sign.RISCV64.copy_public]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
