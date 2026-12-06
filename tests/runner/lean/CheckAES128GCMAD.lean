import Proofs.AES128GCMADEqual
import Lean.Util.CollectAxioms

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.AES128GCMAD.RISCV64
open Crypto.AES128GCMAE.RISCV64 (SailPath)

set_option maxRecDepth 11000

example : ∀ {base : Addr} (call : Invocation base) (env : Environment call),
    ∃ (out : Machine × CPU) (events : List (List Access)),
      SailPath env.schedule 0 call.machine call.cpu events out.1 out.2 ∧
      events.length ≤ budget call ∧ Result call out.2 out.1 ∧
      ∀ group ∈ events, ∀ access ∈ group.map memoryEvent, CallAccess call.scope access :=
  aes128_gcm_ad.equal.referenceAndSafety

example : ∀ {base : Addr} (a b : Invocation base) (envA : Environment a) (envB : Environment b),
    SamePublic a b → ∀ _ : Unit, ∃ (left right : Machine × CPU) (events : List (List Access)) (cost : Nat),
      (SailPath envA.schedule 0 a.machine a.cpu events left.1 left.2 ∧ cost = events.length) ∧
      (SailPath envB.schedule 0 b.machine b.cpu events right.1 right.2 ∧ cost = events.length) :=
  aes128_gcm_ad.equal.instructionTiming

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.AES128GCMAD.ARM64.aes128_gcm_ad.equal,
    ``Crypto.AES128GCMAD.X86_64.aes128_gcm_ad.equal,
    ``Crypto.AES128GCMAD.RISCV64.aes128_gcm_ad.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  logInfo m!"SAIL CLAIM PASS Crypto.AES128GCMAD.RISCV64.aes128_gcm_ad.equal"
