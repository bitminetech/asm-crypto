import Proofs.Secp256k1Sign.ReturnPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.Spills.after,
    ``Crypto.Secp256k1.Sign.Spills.word,
    ``Crypto.Secp256k1.Sign.Spills.read,
    ``Crypto.Secp256k1.Sign.Spills.readable,
    ``Crypto.Secp256k1.Sign.ARM64.return_effect,
    ``Crypto.Secp256k1.Sign.ARM64.return_public,
    ``Crypto.Secp256k1.Sign.ARM64.return_replay,
    ``Crypto.Secp256k1.Sign.ARM64.linked_return_pair,
    ``Crypto.Secp256k1.Sign.X86_64.return_effect,
    ``Crypto.Secp256k1.Sign.X86_64.return_public,
    ``Crypto.Secp256k1.Sign.X86_64.return_replay,
    ``Crypto.Secp256k1.Sign.X86_64.linked_return_pair,
    ``Crypto.Secp256k1.Sign.RISCV64.return_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.return_public,
    ``Crypto.Secp256k1.Sign.RISCV64.return_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.linked_return_pair,
    ``Crypto.Secp256k1.Sign.ARM64.restore_result,
    ``Crypto.Secp256k1.Sign.ARM64.closing_checked,
    ``Crypto.Secp256k1.Sign.X86_64.restore_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.restore_result,
    ``Crypto.Secp256k1.Sign.RISCV64.closing_grants]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
