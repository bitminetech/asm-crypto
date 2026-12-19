import Proofs.Secp256k1Sign.Initialization
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.place_seed,
    ``Crypto.Secp256k1.Sign.SeedPlacement.table,
    ``Crypto.Secp256k1.Sign.SigningFrame.keep,
    ``Crypto.Secp256k1.Sign.SeedPlacement.ready,
    ``Crypto.Secp256k1.Sign.ARM64.material_placed,
    ``Crypto.Secp256k1.Sign.ARM64.SeedInputs.scalars,
    ``Crypto.Secp256k1.Sign.ARM64.material_effect,
    ``Crypto.Secp256k1.Sign.ARM64.initialize_signer,
    ``Crypto.Secp256k1.Sign.X86_64.material_placed,
    ``Crypto.Secp256k1.Sign.X86_64.SeedInputs.scalars,
    ``Crypto.Secp256k1.Sign.X86_64.material_effect,
    ``Crypto.Secp256k1.Sign.X86_64.initialize_signer,
    ``Crypto.Secp256k1.Sign.RISCV64.material_placed,
    ``Crypto.Secp256k1.Sign.RISCV64.SeedInputs.scalars,
    ``Crypto.Secp256k1.Sign.RISCV64.material_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.initialize_signer,
    ``Crypto.Secp256k1.Sign.RISCV64.SeedInputs.cursor,
    ``Crypto.Secp256k1.Sign.RISCV64.SeedInputs.clear]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
