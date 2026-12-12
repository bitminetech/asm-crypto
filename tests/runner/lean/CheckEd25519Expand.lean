import Proofs.Ed25519Expand.AllEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Ed25519.Expand

example {base profile} (call : ARM64.Invocation base profile) (env : call.env) events out
    (ran : (ARM64.specification profile).scheduled call env events out) (fpcr : BitVec 32) :
    Crypto.SHA512Final.ARM64.FramedSchedule env 0 ⟨call.cpu, fpcr⟩ events ⟨out, fpcr⟩ := ran fpcr

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.Expand.ARM64.ed25519_expand.equal,
    ``Crypto.Ed25519.Expand.X86_64.ed25519_expand.equal,
    ``Crypto.Ed25519.Expand.RISCV64.ed25519_expand.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    unless axioms.size == allowed.size && axioms.all allowed.contains do
      throwError "Unexpected axioms in {claim}: {axioms}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
  logInfo "FPCR CLAIM PASS Crypto.Ed25519.Expand.ARM64.ed25519_expand.equal"
