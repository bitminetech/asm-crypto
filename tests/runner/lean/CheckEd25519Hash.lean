import Proofs.Ed25519Hash.AllEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Ed25519.Hash.ARM64
open Crypto.SHA512Final.ARM64 (FramedSchedule)

example (profile : LinkProfile) {base} (call : Invocation profile base)
    (env : call.env) events out
    (ran : (specification profile).scheduled call env events out) : out.fpcr = call.fpcr :=
  FramedSchedule.preservesFPCR ran

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.Hash.ARM64.ed25519_hash.equal,
    ``Crypto.Ed25519.Hash.X86_64.ed25519_hash.equal,
    ``Crypto.Ed25519.Hash.RISCV64.ed25519_hash.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    unless axioms.size == allowed.size && axioms.all allowed.contains do
      throwError "Unexpected axioms in {claim}: {axioms}"
    logInfo m!"AXIOMS PASS {claim}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.checkRegistered claims 1
  logInfo "FPCR CLAIM PASS Crypto.Ed25519.Hash.ARM64.ed25519_hash.equal"
