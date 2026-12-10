import Proofs.BlsFpSqrt.ARMStandardSquareGeometry
import Proofs.BlsFpSqrt.ARMStandardReadability
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
theorem keep_readable {base : Address} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (p : Address) (width : Nat)
    (read : s.mem.canRead p width = true) : t.mem.canRead p width = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep localCode => exact Crypto.BlsFpSqrt.ARM64.Readability.local_readable _ localCode _ p width read
    | call => exact read
    | pure pureCode => rwa [pureCode.keepsMemory]

theorem keep_writable {base : Address} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (p : Address) (width : Nat)
    (write : s.mem.canWrite p width = true) : t.mem.canWrite p width = true := by
  unfold Memory.canWrite at *
  rwa [allPerm_eq_of_perm path.keeps_permissions]

end Crypto.BlsFpSqrt.ARM64.Standard
