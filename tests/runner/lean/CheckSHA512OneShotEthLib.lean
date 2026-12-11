import Proofs.SHA512OneShot.EthLibDigest
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.Reference.SHA512Digest.upstream_agrees
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms name
  let forbidden := axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
