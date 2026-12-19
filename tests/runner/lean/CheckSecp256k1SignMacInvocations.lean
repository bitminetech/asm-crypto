import Proofs.Secp256k1Sign.MacInvocations
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.MacFrame.push,
    ``Crypto.Secp256k1.Sign.MacOutput.unpush,
    ``Crypto.Secp256k1.Sign.prepare_separator,
    ``Crypto.Secp256k1.Sign.RequestReady.frame,
    ``Crypto.Secp256k1.Sign.RequestReady.updated,
    ``Crypto.Secp256k1.Sign.RequestReady.public,
    ``Crypto.Secp256k1.Sign.ARM64.mac_child_output,
    ``Crypto.Secp256k1.Sign.ARM64.mac_child_execution,
    ``Crypto.Secp256k1.Sign.ARM64.mac_caller,
    ``Crypto.Secp256k1.Sign.ARM64.mac_resources,
    ``Crypto.Secp256k1.Sign.ARM64.mac_invoke,
    ``Crypto.Secp256k1.Sign.ARM64.mac_child_public,
    ``Crypto.Secp256k1.Sign.X86_64.mac_child_output,
    ``Crypto.Secp256k1.Sign.X86_64.mac_child_execution,
    ``Crypto.Secp256k1.Sign.X86_64.mac_caller,
    ``Crypto.Secp256k1.Sign.X86_64.mac_resources,
    ``Crypto.Secp256k1.Sign.X86_64.mac_invoke,
    ``Crypto.Secp256k1.Sign.X86_64.mac_child_public,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_child_output,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_child_execution,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_caller,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_resources,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_invoke,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_child_public,
    ``Crypto.Secp256k1.Sign.X86_64.serial_trace]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
