import Proofs.Secp256k1Sign.CallPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.common_sites,
    ``Crypto.Secp256k1.Sign.ARM64.transfer_checked,
    ``Crypto.Secp256k1.Sign.ARM64.transfer_effect,
    ``Crypto.Secp256k1.Sign.ARM64.transfer_public,
    ``Crypto.Secp256k1.Sign.ARM64.transfer_replay,
    ``Crypto.Secp256k1.Sign.X86_64.transfer_checked,
    ``Crypto.Secp256k1.Sign.X86_64.transfer_effect,
    ``Crypto.Secp256k1.Sign.X86_64.transfer_public,
    ``Crypto.Secp256k1.Sign.X86_64.transfer_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.transfer_checked,
    ``Crypto.Secp256k1.Sign.RISCV64.transfer_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.transfer_public,
    ``Crypto.Secp256k1.Sign.RISCV64.transfer_replay]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
