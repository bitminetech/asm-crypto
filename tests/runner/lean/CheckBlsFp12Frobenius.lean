import Proofs.BlsFp12FrobeniusEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp12Frobenius.ARM64.bls_fp12_frobenius.equal,
    ``Crypto.BlsFp12Frobenius.X86_64.bls_fp12_frobenius.equal,
    ``Crypto.BlsFp12Frobenius.RISCV64.bls_fp12_frobenius.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1

namespace FrobeniusAuditRegression

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)

inductive NoRetirement (environment : Unit) :
    Nat → Machine → CPU → List (List Observation) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : NoRetirement environment tick m s [] m s
  | pretend (tick : Nat) (m n : Machine) (s t : CPU) (trace : List (List Observation)) :
      NoRetirement environment tick m s trace n t

open Lean Elab Command in
run_cmd liftTermElabM do
  let realScalar := ``Crypto.BlsFp12Frobenius.RISCV64.SailRun
  let realPath := ``Crypto.BlsFp12Frobenius.RISCV64.SailPath
  let fake := ``NoRetirement
  if ← Crypto.SailClaimAudit.composedScheduleChecked fake realScalar then
    throwError "A composed schedule without official segment evidence passed"
  if ← Crypto.SailClaimAudit.composedScheduleChecked realPath fake then
    throwError "A scalar schedule without stepScalar retirement evidence passed"

end FrobeniusAuditRegression
