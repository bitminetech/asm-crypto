import Proofs.SHA512Update.ARM64Equal
import Proofs.SHA512Update.X86Equal
import Proofs.SHA512Update.RISCV64Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Baseline
open Crypto.SHA512Update

example : Stateless.Equal ARM64.sha512_update.requirements := ARM64.sha512_update.equal
example : Stateless.Equal X86_64.sha512_update.requirements := X86_64.sha512_update.equal
example : Stateless.Equal RISCV64.sha512_update.requirements := RISCV64.sha512_update.equal

example {base} (call : ARM64.Invocation base) (env : call.env) events out
    (ran : ARM64.specification.scheduled call env events out) (fpcr : BitVec 32) :
    Crypto.SHA512Final.ARM64.FramedSchedule env 0 ⟨call.actual, fpcr⟩ events ⟨out, fpcr⟩ :=
  ran fpcr

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.SHA512Update.ARM64.sha512_update.equal,
    ``Crypto.SHA512Update.X86_64.sha512_update.equal,
    ``Crypto.SHA512Update.RISCV64.sha512_update.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered claims 1
  logInfo "FPCR CLAIM PASS Crypto.SHA512Update.ARM64.sha512_update.equal"
