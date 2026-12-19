import Proofs.Secp256k1Sign.PointInputs
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.LocalWords.word,
    ``Crypto.Secp256k1.Sign.LocalWords.generator,
    ``Crypto.Secp256k1.Sign.LocalWords.product,
    ``Crypto.Secp256k1.Sign.Coordinates.canonical,
    ``Crypto.Secp256k1.Sign.affine_decoded,
    ``Crypto.Secp256k1.Sign.ARM64.Multiply.invocation,
    ``Crypto.Secp256k1.Sign.ARM64.Affine.invocation,
    ``Crypto.Secp256k1.Sign.ARM64.point_locals,
    ``Crypto.Secp256k1.Sign.ARM64.mul_inputs,
    ``Crypto.Secp256k1.Sign.ARM64.mul_coordinates,
    ``Crypto.Secp256k1.Sign.ARM64.affine_bounds,
    ``Crypto.Secp256k1.Sign.ARM64.affine_x,
    ``Crypto.Secp256k1.Sign.X86_64.Multiply.invocation,
    ``Crypto.Secp256k1.Sign.X86_64.Affine.invocation,
    ``Crypto.Secp256k1.Sign.X86_64.point_locals,
    ``Crypto.Secp256k1.Sign.X86_64.mul_inputs,
    ``Crypto.Secp256k1.Sign.X86_64.mul_coordinates,
    ``Crypto.Secp256k1.Sign.X86_64.affine_bounds,
    ``Crypto.Secp256k1.Sign.X86_64.affine_x,
    ``Crypto.Secp256k1.Sign.RISCV64.Multiply.invocation,
    ``Crypto.Secp256k1.Sign.RISCV64.Affine.invocation,
    ``Crypto.Secp256k1.Sign.RISCV64.point_locals,
    ``Crypto.Secp256k1.Sign.RISCV64.mul_inputs,
    ``Crypto.Secp256k1.Sign.RISCV64.mul_coordinates,
    ``Crypto.Secp256k1.Sign.RISCV64.affine_bounds,
    ``Crypto.Secp256k1.Sign.RISCV64.affine_x,
    ``Crypto.Secp256k1.Sign.X86_64.x86_limbs]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
