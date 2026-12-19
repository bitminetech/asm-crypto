import Proofs.Secp256k1Sign.ScalarChains
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.scalar_order,
    ``Crypto.Secp256k1.Sign.power_site,
    ``Crypto.Secp256k1.Sign.scalar_update,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.transfer,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.access,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.enter,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.leaf,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.power,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarPath.result,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarCursor.advance,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarCursor.paired,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarEnd.prepend,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarCursor.sequence,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarEnd.value,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.transfer,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.access,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.enter,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.leaf,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.power,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarPath.result,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarCursor.advance,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarCursor.paired,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarEnd.prepend,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarCursor.sequence,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarEnd.value,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.transfer,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.access,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.enter,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.leaf,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.power,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarPath.result,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarCursor.advance,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarCursor.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarEnd.prepend,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarCursor.sequence,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarEnd.value]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
