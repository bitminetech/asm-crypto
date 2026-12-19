import Proofs.Secp256k1Sign.MacLayout
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.BytesAt.transport,
    ``Crypto.Secp256k1.Sign.BytesAt.append,
    ``Crypto.Secp256k1.Sign.MacState.refresh,
    ``Crypto.Secp256k1.Sign.MacState.transport,
    ``Crypto.Secp256k1.Sign.MacState.prepare,
    ``Crypto.Secp256k1.Sign.separator_byte,
    ``Crypto.Secp256k1.Sign.MacState.ready,
    ``Crypto.Secp256k1.Sign.MacState.forget,
    ``Crypto.Secp256k1.Sign.MacState.keep,
    ``Crypto.Secp256k1.Sign.MacState.save,
    ``Crypto.Secp256k1.Sign.MacState.after_call,
    ``Crypto.Secp256k1.Sign.Mac.enough,
    ``Crypto.Secp256k1.Sign.MacUntouched.separate,
    ``Crypto.Secp256k1.Sign.MacOutput.prefix,
    ``Crypto.Secp256k1.Sign.MacOutput.preserved,
    ``Crypto.Secp256k1.Sign.MacOutput.finish,
    ``Crypto.Secp256k1.Sign.mac_layout]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
