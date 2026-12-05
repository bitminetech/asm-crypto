import Proofs.BlsFp12MulLine.ARMLinked
import Proofs.BlsFp12Mul.ARMReadability
import Proofs.ARM64.ImportedPermissionView

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (localInstruction local_cases extraScalar)
open Crypto.ChaCha20.ARM64 (execute)

theorem LinkedExecution.readable {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep allowed => exact BlsFp12Mul.ARM64.local_readable _ allowed _ p n read
    | call => exact read

end Crypto.BlsFp12MulLine.ARM64
