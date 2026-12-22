import Proofs.Secp256k1Sign.PointResources
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.Stable.refl,
    ``Crypto.Secp256k1.Sign.Stable.trans,
    ``Crypto.Secp256k1.Sign.Stable.range,
    ``Crypto.Secp256k1.Sign.Stable.read8,
    ``Crypto.Secp256k1.Sign.Stable.exec,
    ``Crypto.Secp256k1.Sign.ClearRange.region,
    ``Crypto.Secp256k1.Sign.ClearRange.mac,
    ``Crypto.Secp256k1.Sign.Stable.read,
    ``Crypto.Secp256k1.Sign.Stable.block,
    ``Crypto.Secp256k1.Sign.Stable.first,
    ``Crypto.Secp256k1.Sign.Stable.word,
    ``Crypto.Secp256k1.Sign.Stable.push,
    ``Crypto.Secp256k1.Sign.ARM64.stable_code,
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.Context.transport,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.Context.transport,
    ``Crypto.Secp256k1.Sign.ARM64.point_stable,
    ``Crypto.Secp256k1.Sign.X86_64.stable_code,
    ``Crypto.Secp256k1.Sign.X86_64.Multiply.Context.transport,
    ``Crypto.Secp256k1.Sign.X86_64.Affine.Context.transport,
    ``Crypto.Secp256k1.Sign.X86_64.point_stable,
    ``Crypto.Secp256k1.Sign.RISCV64.stable_code,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.Context.transport,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.Context.transport,
    ``Crypto.Secp256k1.Sign.RISCV64.point_stable,
    ``Crypto.Secp256k1.Sign.RISCV64.stable_exec]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
