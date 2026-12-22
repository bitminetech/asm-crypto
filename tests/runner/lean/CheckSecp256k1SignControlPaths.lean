import Proofs.Secp256k1Sign.ControlPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.control_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.header_effect,
    ``Crypto.Secp256k1.Sign.ARM64.header_public,
    ``Crypto.Secp256k1.Sign.ARM64.count_effect,
    ``Crypto.Secp256k1.Sign.ARM64.count_public,
    ``Crypto.Secp256k1.Sign.ARM64.seedControl_replay,
    ``Crypto.Secp256k1.Sign.ARM64.countControl_replay,
    ``Crypto.Secp256k1.Sign.ARM64.retryControl_replay,
    ``Crypto.Secp256k1.Sign.X86_64.control_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.header_effect,
    ``Crypto.Secp256k1.Sign.X86_64.header_public,
    ``Crypto.Secp256k1.Sign.X86_64.count_effect,
    ``Crypto.Secp256k1.Sign.X86_64.count_public,
    ``Crypto.Secp256k1.Sign.X86_64.seedControl_replay,
    ``Crypto.Secp256k1.Sign.X86_64.countControl_replay,
    ``Crypto.Secp256k1.Sign.X86_64.retryControl_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.control_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.header_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.header_public,
    ``Crypto.Secp256k1.Sign.RISCV64.count_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.count_public,
    ``Crypto.Secp256k1.Sign.RISCV64.seedControl_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.countControl_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.retryControl_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.seed_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.seed_public,
    ``Crypto.Secp256k1.Sign.RISCV64.testSeed_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.testFirst_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.secondSeed_replay,
    ``Crypto.Secp256k1.Sign.X86_64.dec_effect]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
