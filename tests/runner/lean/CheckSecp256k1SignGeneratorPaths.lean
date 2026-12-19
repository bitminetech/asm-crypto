import Proofs.Secp256k1Sign.GeneratorPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.PointContext.transfer,
    ``Crypto.Secp256k1.Sign.ARM64.PointContext.access,
    ``Crypto.Secp256k1.Sign.ARM64.PointContext.enter,
    ``Crypto.Secp256k1.Sign.ARM64.PointContext.multiply,
    ``Crypto.Secp256k1.Sign.ARM64.PointContext.after_mul,
    ``Crypto.Secp256k1.Sign.ARM64.PointContext.normalize,
    ``Crypto.Secp256k1.Sign.ARM64.PointContext.after_affine,
    ``Crypto.Secp256k1.Sign.ARM64.GeneratorStart.first,
    ``Crypto.Secp256k1.Sign.ARM64.GeneratorStart.paired,
    ``Crypto.Secp256k1.Sign.ARM64.GeneratorPath.result,
    ``Crypto.Secp256k1.Sign.ARM64.Generated.frame,
    ``Crypto.Secp256k1.Sign.ARM64.Generated.slots,
    ``Crypto.Secp256k1.Sign.ARM64.Generated.mac,
    ``Crypto.Secp256k1.Sign.X86_64.PointContext.transfer,
    ``Crypto.Secp256k1.Sign.X86_64.PointContext.access,
    ``Crypto.Secp256k1.Sign.X86_64.PointContext.enter,
    ``Crypto.Secp256k1.Sign.X86_64.PointContext.multiply,
    ``Crypto.Secp256k1.Sign.X86_64.PointContext.after_mul,
    ``Crypto.Secp256k1.Sign.X86_64.PointContext.normalize,
    ``Crypto.Secp256k1.Sign.X86_64.PointContext.after_affine,
    ``Crypto.Secp256k1.Sign.X86_64.GeneratorStart.first,
    ``Crypto.Secp256k1.Sign.X86_64.GeneratorStart.paired,
    ``Crypto.Secp256k1.Sign.X86_64.GeneratorPath.result,
    ``Crypto.Secp256k1.Sign.X86_64.Generated.frame,
    ``Crypto.Secp256k1.Sign.X86_64.Generated.slots,
    ``Crypto.Secp256k1.Sign.X86_64.Generated.mac,
    ``Crypto.Secp256k1.Sign.RISCV64.PointContext.transfer,
    ``Crypto.Secp256k1.Sign.RISCV64.PointContext.access,
    ``Crypto.Secp256k1.Sign.RISCV64.PointContext.enter,
    ``Crypto.Secp256k1.Sign.RISCV64.PointContext.multiply,
    ``Crypto.Secp256k1.Sign.RISCV64.PointContext.after_mul,
    ``Crypto.Secp256k1.Sign.RISCV64.PointContext.normalize,
    ``Crypto.Secp256k1.Sign.RISCV64.PointContext.after_affine,
    ``Crypto.Secp256k1.Sign.RISCV64.GeneratorStart.first,
    ``Crypto.Secp256k1.Sign.RISCV64.GeneratorStart.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.GeneratorPath.result,
    ``Crypto.Secp256k1.Sign.RISCV64.Generated.frame,
    ``Crypto.Secp256k1.Sign.RISCV64.Generated.slots,
    ``Crypto.Secp256k1.Sign.RISCV64.Generated.mac]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
