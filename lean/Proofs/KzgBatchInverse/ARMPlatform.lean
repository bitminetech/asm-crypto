import Proofs.KzgBatchInverse.ARMLocal
import Proofs.BlsG1Uncompress.ARMPlatformScan
import Proofs.BlsG1Double.ARMPlatform
import Proofs.BlsG1Compress.ARMPlatform
import Proofs.BlsG1Mul.ARMStandardDoubleView

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

namespace Crypto.Kzg.BatchInverse.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG1Uncompress.ARM64 (keepsPlatform frame_checked fetched_checked)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.Kzg.BatchInverse.Image (arm64Instructions)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

private theorem wrapper_platform :
    (routineImage arm64Instructions 0#64).code.length = 4 * 94 ∧
    ∀ i : Fin 94, ((Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

private theorem header_platform :
    (routineImage Crypto.Kzg.FrInverse.Qualified.arm64Prefix 0#64).code.length = 4 * 3 ∧
    ∀ i : Fin 3, ((Crypto.Poly1305.ARM64.decodeAt (routineImage Crypto.Kzg.FrInverse.Qualified.arm64Prefix) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) : RegisterFrame protectedRegister s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step s _ op image _ allowed live atPC fetched tail ih =>
    apply RegisterFrame.trans _ ih
    cases image with
    | main => exact frame_checked s op (fetched_checked arm64Instructions base s.pc op 94
        wrapper_platform.1 wrapper_platform.2 atPC)
    | callee part =>
      cases part with
      | inverse =>
        exact frame_checked s op (fetched_checked _ (inverseBase base) s.pc op 3
          header_platform.1 header_platform.2 atPC)
      | child r =>
        exact Crypto.Kzg.FrPow.ARM64.path_keeps (base := Inversion.powerAt (inverseBase base))
          (.step (routine := r) allowed live atPC fetched (.nil _ tail.first_running))

#print axioms path_platform

end Crypto.Kzg.BatchInverse.ARM64
