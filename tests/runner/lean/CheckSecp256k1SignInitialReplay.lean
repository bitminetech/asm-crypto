import Proofs.Secp256k1Sign.InitialReplay
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.setup_public,
    ``Crypto.Secp256k1.Sign.ARM64.initial_public,
    ``Crypto.Secp256k1.Sign.ARM64.initial_replay,
    ``Crypto.Secp256k1.Sign.X86_64.setup_public,
    ``Crypto.Secp256k1.Sign.X86_64.initial_public,
    ``Crypto.Secp256k1.Sign.X86_64.initial_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.setup_public,
    ``Crypto.Secp256k1.Sign.RISCV64.initial_public,
    ``Crypto.Secp256k1.Sign.RISCV64.initial_replay]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
