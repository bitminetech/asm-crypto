import Proofs.Ed25519Sign
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Ed25519.Sign.ARM64

example (profile : Crypto.Ed25519.Hash.ARM64.LinkProfile) {base} (call : Invocation profile base)
    (env : call.env) events out (ran : (specification profile).scheduled call env events out) (fpcr : BitVec 32) :
    Schedule env 0 ⟨call.cpu, fpcr⟩ events ⟨out, fpcr⟩ := ran fpcr

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.Sign.ARM64.ed25519_sign.equal,
    ``Crypto.Ed25519.Sign.X86_64.ed25519_sign.equal,
    ``Crypto.Ed25519.Sign.RISCV64.ed25519_sign.equal]
  let bridges := #[
    ``Crypto.Ed25519.Sign.signature_composition,
    ``Crypto.Ed25519.Sign.multiply,
    ``Crypto.Ed25519.Sign.point_encoding]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims ++ bridges do
    let axioms ← collectAxioms claim
    unless (!claims.contains claim || axioms.size == allowed.size) && axioms.all allowed.contains do
      throwError "Unexpected axioms in {claim}: {axioms}"
    logInfo m!"AXIOMS PASS {claim}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.checkRegistered claims 1
  logInfo "FPCR CLAIM PASS Crypto.Ed25519.Sign.ARM64.ed25519_sign.equal"
