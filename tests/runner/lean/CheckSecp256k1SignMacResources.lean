import Proofs.Secp256k1Sign.MacResources
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.stable_header,
    ``Crypto.Secp256k1.Sign.MacStep.stable,
    ``Crypto.Secp256k1.Sign.ARM64.MacImages.transfer,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.transfer,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.writes,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.launch,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.entry_stable,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.clear,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.environment,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.invoke,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.after_mac,
    ``Crypto.Secp256k1.Sign.ARM64.SignerContext.after_draw,
    ``Crypto.Secp256k1.Sign.X86_64.MacImages.transfer,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.transfer,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.writes,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.launch,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.entry_stable,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.clear,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.environment,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.invoke,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.after_mac,
    ``Crypto.Secp256k1.Sign.X86_64.SignerContext.after_draw,
    ``Crypto.Secp256k1.Sign.RISCV64.MacImages.transfer,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.transfer,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.writes,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.launch,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.entry_stable,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.clear,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.environment,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.invoke,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.after_mac,
    ``Crypto.Secp256k1.Sign.RISCV64.SignerContext.after_draw,
    ``Crypto.Secp256k1.Sign.RISCV64.stable_routine,
    ``Crypto.Secp256k1.Sign.RISCV64.stable_sha]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
