import Proofs.SHA512Blocks.ARM64Equal
import Proofs.SHA512Blocks.X86Equal
import Proofs.SHA512Blocks.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.SHA512Blocks

example : Stateless.Equal ARM64.sha512_blocks.requirements := ARM64.sha512_blocks.equal
example : Stateless.Equal X86_64.sha512_blocks.requirements := X86_64.sha512_blocks.equal
example : Stateless.Equal RISCV64.sha512_blocks.requirements := RISCV64.sha512_blocks.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.SHA512Blocks.ARM64.sha512_blocks.equal,
    ``Crypto.SHA512Blocks.X86_64.sha512_blocks.equal,
    ``Crypto.SHA512Blocks.RISCV64.sha512_blocks.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
