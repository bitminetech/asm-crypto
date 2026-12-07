import Proofs.SHA512Final.ARM64Equal
import Proofs.SHA512Final.X86Equal
import Proofs.SHA512Final.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.SHA512Final

example : Stateless.Equal ARM64.sha512_final.requirements := ARM64.sha512_final.equal
example : Stateless.Equal X86_64.sha512_final.requirements := X86_64.sha512_final.equal
example : Stateless.Equal RISCV64.sha512_final.requirements := RISCV64.sha512_final.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.SHA512Final.ARM64.sha512_final.equal,
    ``Crypto.SHA512Final.X86_64.sha512_final.equal,
    ``Crypto.SHA512Final.RISCV64.sha512_final.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
