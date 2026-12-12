import Proofs.Ed25519Hash.ReferenceBridge
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in #[``Crypto.Ed25519.Hash.streaming_agrees, ``Crypto.Ed25519.Hash.byteList_agrees] do
    let axioms ← collectAxioms claim
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {claim}: {axioms}"
    logInfo m!"AXIOMS PASS {claim}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
