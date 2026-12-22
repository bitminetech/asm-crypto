import Proofs.Secp256k1Sign.ResiduePaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.residue_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.residue_head,
    ``Crypto.Secp256k1.Sign.ARM64.residue_effect,
    ``Crypto.Secp256k1.Sign.ARM64.residue_public,
    ``Crypto.Secp256k1.Sign.ARM64.residue_replay,
    ``Crypto.Secp256k1.Sign.X86_64.residue_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.residue_head,
    ``Crypto.Secp256k1.Sign.X86_64.residue_effect,
    ``Crypto.Secp256k1.Sign.X86_64.residue_public,
    ``Crypto.Secp256k1.Sign.X86_64.residue_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.residue_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.residue_head,
    ``Crypto.Secp256k1.Sign.RISCV64.residue_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.residue_public,
    ``Crypto.Secp256k1.Sign.RISCV64.residue_replay,
    ``Crypto.Secp256k1.Sign.ARM64.store_r_effect,
    ``Crypto.Secp256k1.Sign.ARM64.store_r_public,
    ``Crypto.Secp256k1.Sign.X86_64.residue_grants,
    ``Crypto.Secp256k1.Sign.X86_64.reduction_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.residue_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.reduction_grants]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
