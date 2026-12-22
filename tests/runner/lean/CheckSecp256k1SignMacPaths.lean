import Proofs.Secp256k1Sign.MacPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.mac_word_cell,
    ``Crypto.Secp256k1.Sign.mac_word_align,
    ``Crypto.Secp256k1.Sign.mac_word_read,
    ``Crypto.Secp256k1.Sign.mac_word_write,
    ``Crypto.Secp256k1.Sign.ARM64.LaunchAccess.setup,
    ``Crypto.Secp256k1.Sign.ARM64.LaunchAccess.site_pc,
    ``Crypto.Secp256k1.Sign.ARM64.LaunchAccess.called,
    ``Crypto.Secp256k1.Sign.ARM64.launch_replay,
    ``Crypto.Secp256k1.Sign.ARM64.launch_public,
    ``Crypto.Secp256k1.Sign.ARM64.mac_core,
    ``Crypto.Secp256k1.Sign.ARM64.mac_core_public,
    ``Crypto.Secp256k1.Sign.ARM64.MacCore.tag_access,
    ``Crypto.Secp256k1.Sign.ARM64.MacCore.finished,
    ``Crypto.Secp256k1.Sign.ARM64.mac_events_public,
    ``Crypto.Secp256k1.Sign.X86_64.LaunchAccess.setup,
    ``Crypto.Secp256k1.Sign.X86_64.LaunchAccess.site_pc,
    ``Crypto.Secp256k1.Sign.X86_64.LaunchAccess.called,
    ``Crypto.Secp256k1.Sign.X86_64.launch_replay,
    ``Crypto.Secp256k1.Sign.X86_64.launch_public,
    ``Crypto.Secp256k1.Sign.X86_64.mac_core,
    ``Crypto.Secp256k1.Sign.X86_64.mac_core_public,
    ``Crypto.Secp256k1.Sign.X86_64.MacCore.tag_access,
    ``Crypto.Secp256k1.Sign.X86_64.MacCore.finished,
    ``Crypto.Secp256k1.Sign.X86_64.mac_events_public,
    ``Crypto.Secp256k1.Sign.RISCV64.LaunchAccess.setup,
    ``Crypto.Secp256k1.Sign.RISCV64.LaunchAccess.site_pc,
    ``Crypto.Secp256k1.Sign.RISCV64.LaunchAccess.called,
    ``Crypto.Secp256k1.Sign.RISCV64.launch_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.launch_public,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_core,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_core_public,
    ``Crypto.Secp256k1.Sign.RISCV64.MacCore.tag_access,
    ``Crypto.Secp256k1.Sign.RISCV64.MacCore.finished,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_events_public,
    ``Crypto.Secp256k1.Sign.X86_64.LaunchAccess.dst]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
