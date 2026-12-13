import Proofs.Ed25519Verify
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.Verify.ARM64.ed25519_verify.equal,
    ``Crypto.Ed25519.Verify.X86_64.ed25519_verify.equal,
    ``Crypto.Ed25519.Verify.RISCV64.ed25519_verify.equal]
  let audited := claims ++ #[
    ``Crypto.Ed25519.Verify.ARM64.equal_serial,
    ``Crypto.Ed25519.Verify.X86_64.equal_serial,
    ``Crypto.Ed25519.Verify.RISCV64.equal_serial,
    ``Crypto.Ed25519.Verify.reference_comparison,
    ``Crypto.Ed25519.Verify.accepted_composition]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in audited do
    let axioms ← collectAxioms decl
    unless (!claims.contains decl || axioms.size == allowed.size) && axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"AXIOMS PASS {decl}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.checkRegistered claims 1
