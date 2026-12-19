import Proofs.Secp256k1Sign.InvocationPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.Front.image,
    ``Crypto.Secp256k1.Sign.ARM64.Loader.context,
    ``Crypto.Secp256k1.Sign.ARM64.Loader.table,
    ``Crypto.Secp256k1.Sign.ARM64.Loader.grants,
    ``Crypto.Secp256k1.Sign.ARM64.Invocation.locals,
    ``Crypto.Secp256k1.Sign.ARM64.Invocation.seed,
    ``Crypto.Secp256k1.Sign.ARM64.Invocation.publish,
    ``Crypto.Secp256k1.Sign.ARM64.Invocation.setup,
    ``Crypto.Secp256k1.Sign.ARM64.Invocation.paired,
    ``Crypto.Secp256k1.Sign.ARM64.Invocation.run,
    ``Crypto.Secp256k1.Sign.X86_64.Front.image,
    ``Crypto.Secp256k1.Sign.X86_64.Loader.context,
    ``Crypto.Secp256k1.Sign.X86_64.Loader.table,
    ``Crypto.Secp256k1.Sign.X86_64.Loader.grants,
    ``Crypto.Secp256k1.Sign.X86_64.Invocation.locals,
    ``Crypto.Secp256k1.Sign.X86_64.Invocation.seed,
    ``Crypto.Secp256k1.Sign.X86_64.Invocation.publish,
    ``Crypto.Secp256k1.Sign.X86_64.Invocation.setup,
    ``Crypto.Secp256k1.Sign.X86_64.Invocation.paired,
    ``Crypto.Secp256k1.Sign.X86_64.Invocation.run,
    ``Crypto.Secp256k1.Sign.RISCV64.Front.image,
    ``Crypto.Secp256k1.Sign.RISCV64.Loader.context,
    ``Crypto.Secp256k1.Sign.RISCV64.Loader.table,
    ``Crypto.Secp256k1.Sign.RISCV64.Loader.grants,
    ``Crypto.Secp256k1.Sign.RISCV64.Invocation.locals,
    ``Crypto.Secp256k1.Sign.RISCV64.Invocation.seed,
    ``Crypto.Secp256k1.Sign.RISCV64.Invocation.publish,
    ``Crypto.Secp256k1.Sign.RISCV64.Invocation.setup,
    ``Crypto.Secp256k1.Sign.RISCV64.Invocation.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.Invocation.run]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
