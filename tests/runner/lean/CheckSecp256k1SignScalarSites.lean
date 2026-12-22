import Proofs.Secp256k1Sign.ScalarSites
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.Cell.layout,
    ``Crypto.Secp256k1.Sign.Cell.apart,
    ``Crypto.Secp256k1.Sign.scalar_inputs,
    ``Crypto.Secp256k1.Sign.scalar_initialized,
    ``Crypto.Secp256k1.Sign.ScalarState.initial,
    ``Crypto.Secp256k1.Sign.scalar_written,
    ``Crypto.Secp256k1.Sign.ScalarState.advance,
    ``Crypto.Secp256k1.Sign.field_kind,
    ``Crypto.Secp256k1.Sign.order_modulus,
    ``Crypto.Secp256k1.Sign.OrderAt.transport,
    ``Crypto.Secp256k1.Sign.scalar_right,
    ``Crypto.Secp256k1.Sign.scalar_cell,
    ``Crypto.Secp256k1.Sign.scalar_fit,
    ``Crypto.Secp256k1.Sign.ScalarState.left,
    ``Crypto.Secp256k1.Sign.ScalarState.right,
    ``Crypto.Secp256k1.Sign.ScalarState.field,
    ``Crypto.Secp256k1.Sign.ScalarState.power,
    ``Crypto.Secp256k1.Sign.scalar_store,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarAccess.setup,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarAccess.site_pc,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarAccess.called,
    ``Crypto.Secp256k1.Sign.ARM64.scalar_replay,
    ``Crypto.Secp256k1.Sign.ARM64.scalar_public,
    ``Crypto.Secp256k1.Sign.ARM64.scalar_offsets,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarAccess.positions,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarAccess.stable,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarAccess.values,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarAccess.setup,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarAccess.site_pc,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarAccess.called,
    ``Crypto.Secp256k1.Sign.X86_64.scalar_replay,
    ``Crypto.Secp256k1.Sign.X86_64.scalar_public,
    ``Crypto.Secp256k1.Sign.X86_64.scalar_offsets,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarAccess.positions,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarAccess.stable,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarAccess.values,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarAccess.setup,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarAccess.site_pc,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarAccess.called,
    ``Crypto.Secp256k1.Sign.RISCV64.scalar_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.scalar_public,
    ``Crypto.Secp256k1.Sign.RISCV64.scalar_offsets,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarAccess.positions,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarAccess.stable,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarAccess.values,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarAccess.dst]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
