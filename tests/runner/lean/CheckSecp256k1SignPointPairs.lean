import Proofs.Secp256k1Sign.PointPairs
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.public_inputs,
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.Ready.invoke,
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.Path.value,
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.paired,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.public_inputs,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.Ready.invoke,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.Path.value,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.paired,
    ``Crypto.Secp256k1.Sign.X86_64.Multiply.public_inputs,
    ``Crypto.Secp256k1.Sign.X86_64.Multiply.Ready.invoke,
    ``Crypto.Secp256k1.Sign.X86_64.Multiply.Path.value,
    ``Crypto.Secp256k1.Sign.X86_64.Multiply.paired,
    ``Crypto.Secp256k1.Sign.X86_64.Affine.public_inputs,
    ``Crypto.Secp256k1.Sign.X86_64.Affine.Ready.invoke,
    ``Crypto.Secp256k1.Sign.X86_64.Affine.Path.value,
    ``Crypto.Secp256k1.Sign.X86_64.Affine.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.public_inputs,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.Ready.invoke,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.Path.value,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.public_inputs,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.Ready.invoke,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.Path.value,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.paired]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
