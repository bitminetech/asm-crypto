import Proofs.Secp256k1Sign.ChoicePaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ChoiceWrite.stable,
    ``Crypto.Secp256k1.Sign.ChoiceWrite.frame,
    ``Crypto.Secp256k1.Sign.ChoiceWrite.mac,
    ``Crypto.Secp256k1.Sign.ARM64.copy_grants,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.pack,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.pick,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.position,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.first,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.replay,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.stack,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.paired,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.ready,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.copy_pc,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.code,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.permitted,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.finish,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.execute_pair,
    ``Crypto.Secp256k1.Sign.ARM64.ChoicePath.write,
    ``Crypto.Secp256k1.Sign.X86_64.copy_grants,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.pack,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.pick,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.position,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.first,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.replay,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.stack,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.paired,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.ready,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.copy_pc,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.code,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.permitted,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.finish,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.execute_pair,
    ``Crypto.Secp256k1.Sign.X86_64.ChoicePath.write,
    ``Crypto.Secp256k1.Sign.RISCV64.copy_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.pack,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.pick,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.position,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.first,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.replay,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.stack,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.ready,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.copy_pc,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.code,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.permitted,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.finish,
    ``Crypto.Secp256k1.Sign.RISCV64.Choose.execute_pair,
    ``Crypto.Secp256k1.Sign.RISCV64.ChoicePath.write,
    ``Crypto.Secp256k1.Sign.ARM64.Choose.start,
    ``Crypto.Secp256k1.Sign.X86_64.Choose.start]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
