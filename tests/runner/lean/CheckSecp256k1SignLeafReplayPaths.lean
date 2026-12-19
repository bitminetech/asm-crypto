import Proofs.Secp256k1Sign.LeafReplayPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.AtScalar.leaf_replay,
    ``Crypto.Secp256k1.Sign.ARM64.AtScalar.leaf_public,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.leaf_replay,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.leaf_public,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.leaf_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.leaf_public,
    ``Crypto.Secp256k1.Sign.ARM64.leaf_window,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.leaf_grants,
    ``Crypto.Secp256k1.Sign.X86_64.leaf_saved,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.leaf_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.leaf_saved,
    ``Crypto.Secp256k1.Sign.RISCV64.leaf_access,
    ``Crypto.Secp256k1.Sign.RISCV64.leaf_window]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
