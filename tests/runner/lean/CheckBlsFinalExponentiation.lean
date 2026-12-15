import Proofs.BlsFinalExponentiationEqual
import Lean.Util.CollectAxioms
import Proofs.BlsFinalExponentiation.SailClaimAudit

namespace DroppedObservations

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU MemorySchedule)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto

inductive SailPath {sc : BorrowScope} (env : MemorySchedule sc.protected) :
    Nat → Crypto.RISCV64.SailPort.Machine → CPU → List (List Observation) → Crypto.RISCV64.SailPort.Machine → CPU → Prop where
  | nil (tick : Nat) (m : Crypto.RISCV64.SailPort.Machine) (s : CPU) : SailPath env tick m s [] m s
  | scalar {tick m n s t e} (run : SailRun env tick m s e n t) :
      SailPath env tick m s [] n t
  | inverse {tick m n s t e base} (run : BlsFp12Inverse.RISCV64.SailPath env base tick m s e n t) :
      SailPath env tick m s (nativeEvents e) n t
  | multiply {tick m n s t e base} (run : BlsFp12MulStandard.RISCV64.SailPath env base tick m s e n t) :
      SailPath env tick m s (nativeEvents e) n t
  | power {tick m n s t e child} (run : BlsFp12CyclotomicPow.RISCV64.SailPath child env tick m s e n t) :
      SailPath env tick m s (nativeEvents e) n t
  | frobenius {tick m n s t e} (run : BlsFp12Frobenius.RISCV64.SailPath env tick m s e n t) :
      SailPath env tick m s e n t
  | append {tick m n k s u t e f} (first : SailPath env tick m s e n u)
      (last : SailPath env (tick + e.length) n u f k t) : SailPath env tick m s (e ++ f) k t

end DroppedObservations

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFinalExponentiation.ARM64.bls_final_exponentiation.equal,
    ``Crypto.BlsFinalExponentiation.X86_64.Ambient.bls_final_exponentiation.equal,
    ``Crypto.BlsFinalExponentiation.X86_64.ADX.Ambient.bls_final_exponentiation.equal,
    ``Crypto.BlsFinalExponentiation.RISCV64.bls_final_exponentiation.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: [{String.intercalate ", " (axioms.toList.map toString)}]"
  Crypto.BlsFinalExponentiation.SailClaimAudit.check names[3]!
  liftTermElabM do
    if ← Crypto.BlsFinalExponentiation.SailClaimAudit.composed ``DroppedObservations.SailPath then
      throwError "A scalar segment cannot discard its observations"
  let fpcr := ``Crypto.BlsFinalExponentiation.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
