import Proofs.Secp256k1Sign.LoopPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.RoundAt.count_run,
    ``Crypto.Secp256k1.Sign.ARM64.RoundAt.counted,
    ``Crypto.Secp256k1.Sign.ARM64.RoundAt.count_pair,
    ``Crypto.Secp256k1.Sign.ARM64.RoundAt.decrement,
    ``Crypto.Secp256k1.Sign.ARM64.RoundAt.countdown,
    ``Crypto.Secp256k1.Sign.ARM64.control_chain,
    ``Crypto.Secp256k1.Sign.ARM64.RoundAt.round_pair,
    ``Crypto.Secp256k1.Sign.ARM64.RoundAt.loop_pair,
    ``Crypto.Secp256k1.Sign.X86_64.RoundAt.count_run,
    ``Crypto.Secp256k1.Sign.X86_64.RoundAt.counted,
    ``Crypto.Secp256k1.Sign.X86_64.RoundAt.count_pair,
    ``Crypto.Secp256k1.Sign.X86_64.RoundAt.decrement,
    ``Crypto.Secp256k1.Sign.X86_64.RoundAt.countdown,
    ``Crypto.Secp256k1.Sign.X86_64.control_chain,
    ``Crypto.Secp256k1.Sign.X86_64.RoundAt.round_pair,
    ``Crypto.Secp256k1.Sign.X86_64.RoundAt.loop_pair,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.count_run,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.counted,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.count_pair,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.decrement,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.countdown,
    ``Crypto.Secp256k1.Sign.RISCV64.control_chain,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.round_pair,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.loop_pair,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.low_seed,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.low_run,
    ``Crypto.Secp256k1.Sign.RISCV64.RoundAt.low_branch,
    ``Crypto.Secp256k1.Sign.X86_64.RoundAt.count_target]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
