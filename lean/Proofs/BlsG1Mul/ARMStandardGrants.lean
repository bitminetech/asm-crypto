import Proofs.BlsG1Mul.ARMStandardLinked
import Proofs.Poly1305.ARM64LinkedPermissions

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (local_keeps_read local_permissions)
open Crypto.ChaCha20.ARM64 (execute)

theorem LinkedExecution.keeps_read {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution base s events t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | @step s t i routine events allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | common step =>
      cases step with
      | localStep form => exact local_keeps_read i form s p n read
      | call d => exact read
    | pure effect => simpa only [effect.keepsMemory] using read

theorem LinkedExecution.keeps_permissions {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution base s events t) (p : Word) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t i routine events allowed _ _ _ _ ih =>
    rw [ih]
    cases allowed with
    | common step =>
      cases step with
      | localStep form => exact local_permissions i form s p
      | call d => rfl
    | pure effect => simp only [effect.keepsMemory]

theorem LinkedExecution.keeps_write {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution base s events t) (p : Word) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, run.keeps_permissions, ih]

#print axioms LinkedExecution.keeps_read
#print axioms LinkedExecution.keeps_write
end Crypto.BlsG1Mul.ARM64.Standard
