import Proofs.Secp256k1Sign.MacReturns
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.MacStep.kept,
    ``Crypto.Secp256k1.Sign.MacStep.slots,
    ``Crypto.Secp256k1.Sign.MacStep.state,
    ``Crypto.Secp256k1.Sign.MacStep.value,
    ``Crypto.Secp256k1.Sign.MacState.value_ready,
    ``Crypto.Secp256k1.Sign.MacState.update_ready,
    ``Crypto.Secp256k1.Sign.MacState.initial_ready,
    ``Crypto.Secp256k1.Sign.mac_value,
    ``Crypto.Secp256k1.Sign.mac_update,
    ``Crypto.Secp256k1.Sign.seed_size,
    ``Crypto.Secp256k1.Sign.seed_first,
    ``Crypto.Secp256k1.Sign.seed_second,
    ``Crypto.Secp256k1.Sign.seed_machine,
    ``Crypto.Secp256k1.Sign.draw_machine,
    ``Crypto.Secp256k1.Sign.reject_machine,
    ``Crypto.Secp256k1.Sign.ARM64.mac_finished,
    ``Crypto.Secp256k1.Sign.X86_64.mac_finished,
    ``Crypto.Secp256k1.Sign.RISCV64.mac_finished,
    ``Crypto.Secp256k1.Sign.ARM64.mac_preserves_grants]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
