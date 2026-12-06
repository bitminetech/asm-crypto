import Proofs.SHA512OneShot.ARM64Equal
import Proofs.SHA512OneShot.X86Equal
import Proofs.SHA512OneShot.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.SHA512OneShot

example : Stateless.Equal ARM64.sha512.requirements := ARM64.sha512.equal
example : Stateless.Equal X86_64.sha512.requirements := X86_64.sha512.equal
example : Stateless.Equal RISCV64.sha512.requirements := RISCV64.sha512.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.SHA512OneShot.ARM64.sha512.equal,
    ``Crypto.SHA512OneShot.X86_64.sha512.equal,
    ``Crypto.SHA512OneShot.RISCV64.sha512.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
