import Proofs.BlsFp12CyclotomicPowEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (Machine)

private inductive OpaqueSchedule : Unit → Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop
  | nil (m : Machine) (s : CPU) : OpaqueSchedule () 0 m s [] m s
  | step {m n : Machine} {s t : CPU} {events : List (List Access)} :
      OpaqueSchedule () 1 n t events n t → OpaqueSchedule () 0 m s events n t

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp12CyclotomicPow.ARM64.bls_fp12_cyclotomic_pow.equal,
    ``Crypto.BlsFp12CyclotomicPow.X86_64.bls_fp12_cyclotomic_pow.equal,
    ``Crypto.BlsFp12CyclotomicPow.RISCV64.bls_fp12_cyclotomic_pow.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  if ← liftTermElabM (Crypto.SailClaimAudit.officialCompositionChecked ``OpaqueSchedule 1) then
    throwError "Accepted a composed schedule with no official retirement premise"
