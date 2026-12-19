import Proofs.Secp256k1Sign.PointReturns
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.BufferUpdate.child,
    ``Crypto.Secp256k1.Sign.BufferUpdate.outside,
    ``Crypto.Secp256k1.Sign.BufferUpdate.local_byte,
    ``Crypto.Secp256k1.Sign.BufferUpdate.word,
    ``Crypto.Secp256k1.Sign.BufferUpdate.signing,
    ``Crypto.Secp256k1.Sign.BufferUpdate.slots,
    ``Crypto.Secp256k1.Sign.BufferUpdate.mac,
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.Path.back,
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.Path.update,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.Path.back,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.Path.update,
    ``Crypto.Secp256k1.Sign.X86_64.Multiply.Path.back,
    ``Crypto.Secp256k1.Sign.X86_64.Multiply.Path.update,
    ``Crypto.Secp256k1.Sign.X86_64.Affine.Path.back,
    ``Crypto.Secp256k1.Sign.X86_64.Affine.Path.update,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.Path.back,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.Path.update,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.Path.back,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.Path.update,
    ``Crypto.Secp256k1.Sign.ARM64.linked_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.linked_window,
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.Path.window,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.Path.window,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.Path.window,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.Path.window]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
