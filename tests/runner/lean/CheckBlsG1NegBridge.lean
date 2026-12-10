import Proofs.BlsG1NegCanonicalEqual
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG1Neg.ARM64Actual.Invocation.serialEthLib,
    ``Crypto.BlsG1Neg.RISCV64Actual.Invocation.serialEthLib,
    ``Crypto.BlsG1Neg.X86Profiles.Invocation.serialEthLib]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
