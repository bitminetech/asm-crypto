import Proofs.Secp256k1Sign.MacCycles
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.mac_text,
    ``Crypto.Secp256k1.Sign.MacStep.outside,
    ``Crypto.Secp256k1.Sign.MacStep.signing,
    ``Crypto.Secp256k1.Sign.MacStep.text,
    ``Crypto.Secp256k1.Sign.prepare_rights,
    ``Crypto.Secp256k1.Sign.tag_rights,
    ``Crypto.Secp256k1.Sign.ARM64.MacCore.parent_text,
    ``Crypto.Secp256k1.Sign.ARM64.MacCore.resume,
    ``Crypto.Secp256k1.Sign.ARM64.mac_path,
    ``Crypto.Secp256k1.Sign.ARM64.MacPath.result,
    ``Crypto.Secp256k1.Sign.ARM64.MacPath.public,
    ``Crypto.Secp256k1.Sign.ARM64.MacPath.retain,
    ``Crypto.Secp256k1.Sign.ARM64.MacPath.step,
    ``Crypto.Secp256k1.Sign.X86_64.MacCore.parent_text,
    ``Crypto.Secp256k1.Sign.X86_64.MacCore.resume,
    ``Crypto.Secp256k1.Sign.X86_64.mac_path,
    ``Crypto.Secp256k1.Sign.X86_64.MacPath.result,
    ``Crypto.Secp256k1.Sign.X86_64.MacPath.public,
    ``Crypto.Secp256k1.Sign.X86_64.MacPath.retain,
    ``Crypto.Secp256k1.Sign.X86_64.MacPath.step,
    ``Crypto.Secp256k1.Sign.RISCV64.MacCore.parent_text,
    ``Crypto.Secp256k1.Sign.RISCV64.MacCore.resume,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_path,
    ``Crypto.Secp256k1.Sign.RISCV64.MacPath.result,
    ``Crypto.Secp256k1.Sign.RISCV64.MacPath.public,
    ``Crypto.Secp256k1.Sign.RISCV64.MacPath.retain,
    ``Crypto.Secp256k1.Sign.RISCV64.MacPath.step,
    ``Crypto.Secp256k1.Sign.ARM64.MacPath.grants,
    ``Crypto.Secp256k1.Sign.RISCV64.MacPath.grants,
    ``Crypto.Secp256k1.Sign.X86_64.mac_serial_direction,
    ``Crypto.Secp256k1.Sign.X86_64.MacPath.direction]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
