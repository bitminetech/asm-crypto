import Proofs.Secp256k1Sign.ConstantPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ConstantLoads.outside,
    ``Crypto.Secp256k1.Sign.ConstantLoads.perm,
    ``Crypto.Secp256k1.Sign.ConstantLoads.result,
    ``Crypto.Secp256k1.Sign.ConstantSlots.keep,
    ``Crypto.Secp256k1.Sign.ConstantLoads.initial,
    ``Crypto.Secp256k1.Sign.ARM64.constants_ready,
    ``Crypto.Secp256k1.Sign.ARM64.constants_effect,
    ``Crypto.Secp256k1.Sign.ARM64.constants_public,
    ``Crypto.Secp256k1.Sign.X86_64.constants_ready,
    ``Crypto.Secp256k1.Sign.X86_64.constants_effect,
    ``Crypto.Secp256k1.Sign.X86_64.constants_public,
    ``Crypto.Secp256k1.Sign.RISCV64.constants_ready,
    ``Crypto.Secp256k1.Sign.RISCV64.constants_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.constants_public]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
