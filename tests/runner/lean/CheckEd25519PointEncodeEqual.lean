import Proofs.Ed25519PointEncode.ARM64Equal
import Proofs.Ed25519PointEncode.X86Equal
import Proofs.Ed25519PointEncode.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.Ed25519.PointEncode

example : Stateless.Equal ARM64.crypto_ed25519_point_encode.requirements := ARM64.crypto_ed25519_point_encode.equal
example : Stateless.Equal X86_64.crypto_ed25519_point_encode.requirements := X86_64.crypto_ed25519_point_encode.equal
example : Stateless.Equal RISCV64.crypto_ed25519_point_encode.requirements := RISCV64.crypto_ed25519_point_encode.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.PointEncode.ARM64.crypto_ed25519_point_encode.equal,
    ``Crypto.Ed25519.PointEncode.X86_64.crypto_ed25519_point_encode.equal,
    ``Crypto.Ed25519.PointEncode.RISCV64.crypto_ed25519_point_encode.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
