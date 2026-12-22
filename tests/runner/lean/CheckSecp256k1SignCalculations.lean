import Proofs.Secp256k1Sign.Calculations
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.order_words,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.read_pool,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.read_slot,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarContext.write_slot,
    ``Crypto.Secp256k1.Sign.ARM64.ResidueStart.input,
    ``Crypto.Secp256k1.Sign.ARM64.ResidueStart.replay,
    ``Crypto.Secp256k1.Sign.ARM64.ResidueStart.paired,
    ``Crypto.Secp256k1.Sign.ARM64.ResidueStart.effect,
    ``Crypto.Secp256k1.Sign.ARM64.ResidueStart.update,
    ``Crypto.Secp256k1.Sign.ARM64.ResidueStart.cursor,
    ``Crypto.Secp256k1.Sign.ARM64.Calculate.paired,
    ``Crypto.Secp256k1.Sign.ARM64.Calculation.result,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.order_words,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.read_pool,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.read_slot,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarContext.write_slot,
    ``Crypto.Secp256k1.Sign.X86_64.ResidueStart.input,
    ``Crypto.Secp256k1.Sign.X86_64.ResidueStart.replay,
    ``Crypto.Secp256k1.Sign.X86_64.ResidueStart.paired,
    ``Crypto.Secp256k1.Sign.X86_64.ResidueStart.effect,
    ``Crypto.Secp256k1.Sign.X86_64.ResidueStart.update,
    ``Crypto.Secp256k1.Sign.X86_64.ResidueStart.cursor,
    ``Crypto.Secp256k1.Sign.X86_64.Calculate.paired,
    ``Crypto.Secp256k1.Sign.X86_64.Calculation.result,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.order_words,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.read_pool,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.read_slot,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarContext.write_slot,
    ``Crypto.Secp256k1.Sign.RISCV64.ResidueStart.input,
    ``Crypto.Secp256k1.Sign.RISCV64.ResidueStart.replay,
    ``Crypto.Secp256k1.Sign.RISCV64.ResidueStart.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.ResidueStart.effect,
    ``Crypto.Secp256k1.Sign.RISCV64.ResidueStart.update,
    ``Crypto.Secp256k1.Sign.RISCV64.ResidueStart.cursor,
    ``Crypto.Secp256k1.Sign.RISCV64.Calculate.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.Calculation.result,
    ``Crypto.Secp256k1.Sign.ARM64.ResidueStart.pool]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
