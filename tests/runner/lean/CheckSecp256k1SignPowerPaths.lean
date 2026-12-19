import Proofs.Secp256k1Sign.PowerPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.PowerData.transport,
    ``Crypto.Secp256k1.Sign.ARM64.PowerAccess.ready,
    ``Crypto.Secp256k1.Sign.ARM64.PowerCall.input,
    ``Crypto.Secp256k1.Sign.ARM64.PowerCall.run,
    ``Crypto.Secp256k1.Sign.ARM64.PowerCall.paired,
    ``Crypto.Secp256k1.Sign.ARM64.PowerStart.call,
    ``Crypto.Secp256k1.Sign.ARM64.PowerStart.path,
    ``Crypto.Secp256k1.Sign.ARM64.PowerPath.update,
    ``Crypto.Secp256k1.Sign.ARM64.PowerPath.result,
    ``Crypto.Secp256k1.Sign.ARM64.PowerStart.paired,
    ``Crypto.Secp256k1.Sign.X86_64.PowerAccess.ready,
    ``Crypto.Secp256k1.Sign.X86_64.PowerCall.input,
    ``Crypto.Secp256k1.Sign.X86_64.PowerCall.run,
    ``Crypto.Secp256k1.Sign.X86_64.PowerCall.paired,
    ``Crypto.Secp256k1.Sign.X86_64.PowerStart.call,
    ``Crypto.Secp256k1.Sign.X86_64.PowerStart.path,
    ``Crypto.Secp256k1.Sign.X86_64.PowerPath.update,
    ``Crypto.Secp256k1.Sign.X86_64.PowerPath.result,
    ``Crypto.Secp256k1.Sign.X86_64.PowerStart.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerAccess.ready,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerCall.input,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerCall.run,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerCall.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerStart.call,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerStart.path,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerPath.update,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerPath.result,
    ``Crypto.Secp256k1.Sign.RISCV64.PowerStart.paired]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
