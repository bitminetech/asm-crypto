import Proofs.Ed25519PointAdd.ARM64FPCR
import Proofs.Ed25519PointAdd.X86Equal
import Proofs.Ed25519PointAdd.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.Ed25519.PointAdd

example : Stateless.Equal ARM64.crypto_ed25519_point_add.requirements := ARM64.crypto_ed25519_point_add.equal
example : Stateless.Equal X86_64.crypto_ed25519_point_add.requirements := X86_64.crypto_ed25519_point_add.equal
example : Stateless.Equal RISCV64.crypto_ed25519_point_add.requirements := RISCV64.crypto_ed25519_point_add.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.PointAdd.ARM64.crypto_ed25519_point_add.equal,
    ``Crypto.Ed25519.PointAdd.X86_64.crypto_ed25519_point_add.equal,
    ``Crypto.Ed25519.PointAdd.RISCV64.crypto_ed25519_point_add.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in #[``ARM64.resultWithFPCR, ``ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"FPCR FRAME PASS {claim}: {axioms}"
