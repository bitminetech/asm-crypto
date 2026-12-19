import Proofs.Secp256k1Sign.LeafPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.LeafStart.path,
    ``Crypto.Secp256k1.Sign.ARM64.LeafPath.result,
    ``Crypto.Secp256k1.Sign.ARM64.LeafPath.public,
    ``Crypto.Secp256k1.Sign.X86_64.LeafStart.path,
    ``Crypto.Secp256k1.Sign.X86_64.LeafPath.result,
    ``Crypto.Secp256k1.Sign.X86_64.LeafPath.public,
    ``Crypto.Secp256k1.Sign.RISCV64.LeafStart.path,
    ``Crypto.Secp256k1.Sign.RISCV64.LeafPath.result,
    ``Crypto.Secp256k1.Sign.RISCV64.LeafPath.public]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
