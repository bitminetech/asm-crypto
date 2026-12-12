import Proofs.Keccak256
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.Keccak256.ARM64 in
example {base} (call : Invocation base) (env : call.Schedule) trace out
    (run : specification.scheduled call env trace out) : out.fpcr = call.fpcr :=
  run.1.preservesFPCR

open Crypto.Keccak256.ARM64 in
example {base} (call : Invocation base) (env : call.Schedule) profile trace out cost
    (run : specification.costed call env profile trace out cost) : out.fpcr = call.fpcr :=
  run.1.erase.preservesFPCR

open Crypto.Keccak256.ARM64 in
example {base} (call : Invocation base) out
    (result : specification.result call out) : out.fpcr = call.fpcr :=
  result.2

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Keccak256.ARM64.keccak256.equal,
    ``Crypto.Keccak256.X86_64.keccak256.equal,
    ``Crypto.Keccak256.RISCV64.keccak256.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun dependency => !allowed.contains dependency
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  logInfo "FPCR CLAIM PASS Crypto.Keccak256.ARM64.keccak256.equal"
