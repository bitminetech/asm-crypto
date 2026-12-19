import Proofs.Secp256k1Sign.DrawPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.scalar_result,
    ``Crypto.Secp256k1.Sign.scalar_bound,
    ``Crypto.Secp256k1.Sign.ARM64.draw_replay,
    ``Crypto.Secp256k1.Sign.ARM64.input_operand,
    ``Crypto.Secp256k1.Sign.ARM64.draw_public,
    ``Crypto.Secp256k1.Sign.X86_64.draw_replay,
    ``Crypto.Secp256k1.Sign.X86_64.input_operand,
    ``Crypto.Secp256k1.Sign.X86_64.draw_public,
    ``Crypto.Secp256k1.Sign.RISCV64.draw_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.input_operand,
    ``Crypto.Secp256k1.Sign.RISCV64.draw_public,
    ``Crypto.Secp256k1.Sign.ARM64.mark_pure,
    ``Crypto.Secp256k1.Sign.ARM64.mark_replay,
    ``Crypto.Secp256k1.Sign.X86_64.draw_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.source_grants]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
