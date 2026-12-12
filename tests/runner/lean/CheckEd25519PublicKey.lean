import Proofs.Ed25519PublicKey.AllEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Ed25519.PublicKey.ARM64.Qualified
open Crypto.Ed25519

example (profile : Expand.ARM64.LinkProfile) {base} (c : (specification profile).Call base)
    (env : (specification profile).Environment c) events out
    (ran : (specification profile).scheduled c env events out) :
    Scheduled env 0 c.1.cpu events out.cpu ∧
      Framed env 0 ⟨c.1.cpu, c.2⟩ events out ∧ out.fpcr = c.2 :=
  ⟨ran.1, ran.2, Framed.keepsFPCR ran.2⟩

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.PublicKey.ARM64.Qualified.crypto_ed25519_public_key.equal,
    ``Crypto.Ed25519.PublicKey.X86_64.Qualified.crypto_ed25519_public_key.equal,
    ``Crypto.Ed25519.PublicKey.RISCV64.Qualified.crypto_ed25519_public_key.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.checkRegistered claims 1
  logInfo "FPCR CLAIM PASS Crypto.Ed25519.PublicKey.ARM64.Qualified.crypto_ed25519_public_key.equal"
