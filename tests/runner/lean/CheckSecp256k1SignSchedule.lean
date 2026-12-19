import Proofs.Secp256k1Sign.Frame
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.Frame.argument_layout,
    ``Crypto.Secp256k1.Sign.Frame.separate_bytes,
    ``Crypto.Secp256k1.Sign.Frame.initialized,
    ``Crypto.Secp256k1.Sign.Frame.after_seed,
    ``Crypto.Secp256k1.Sign.runCalls_eq,
    ``Crypto.Secp256k1.Sign.runCalls_valid,
    ``Crypto.Secp256k1.Sign.runCalls_shape,
    ``Crypto.Secp256k1.Sign.two_runs,
    ``Crypto.Secp256k1.Sign.schedules_inhabited,
    ``Crypto.Secp256k1.Sign.calls_eq_reference,
    ``Crypto.Secp256k1.Sign.low_min,
    ``Crypto.Secp256k1.Sign.selectWord_eq,
    ``Crypto.Secp256k1.Sign.operand_bounds,
    ``Crypto.Secp256k1.Sign.budget,
    ``Crypto.Secp256k1.Sign.no_nonce,
    ``Crypto.Secp256k1.Sign.recovery_failure]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
