import Proofs.Ed25519PointDecode.AllEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline Crypto.Ed25519.PointDecode

example : Stateless.Equal ARM64.crypto_ed25519_point_decode.requirements :=
  ARM64.crypto_ed25519_point_decode.equal
example : Stateless.Equal X86_64.crypto_ed25519_point_decode.requirements :=
  X86_64.crypto_ed25519_point_decode.equal
example : Stateless.Equal RISCV64.crypto_ed25519_point_decode.requirements :=
  RISCV64.crypto_ed25519_point_decode.equal

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``ARM64.crypto_ed25519_point_decode.equal,
    ``X86_64.crypto_ed25519_point_decode.equal,
    ``RISCV64.crypto_ed25519_point_decode.equal]
  let approved := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !approved.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.checkRegistered claims 1

open Lean Elab Command in
run_cmd do
  let approved := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in #[``ARM64.CallerGeometry.fpcrFromOriginal, ``ARM64.FramedLinked.frames] do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !approved.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"FPCR FRAME PASS {claim}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
