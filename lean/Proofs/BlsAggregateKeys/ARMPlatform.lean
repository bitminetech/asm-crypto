import Proofs.BlsAggregateKeys.ARMSerial
import Proofs.BlsG1Compress.ARMPlatform
import Proofs.BlsG1Mul.ARMStandardDoubleView

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG1Uncompress.ARM64 (keepsPlatform frame_checked fetched_checked)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.BlsAggregateKeys.Image (arm64Instructions)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

private theorem wrapper_platform :
    (routineImage arm64Instructions 0#64).code.length = 4 * 84 ∧
    ∀ i : Fin 84, ((Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) : RegisterFrame protectedRegister s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step s _ op image _ allowed live atPC fetched tail ih =>
    apply RegisterFrame.trans _ ih
    cases image with
    | main => exact frame_checked s op (fetched_checked arm64Instructions base s.pc op 84
        wrapper_platform.1 wrapper_platform.2 atPC)
    | validate part =>
      exact BlsKeyValidatePoint.ARM64.path_platform
        (.step (routine := part) allowed live atPC fetched (.nil _ tail.first_running))
    | add part =>
      exact BlsG1AddAffine.ARM64.family_platform
        (.step (routine := part) allowed live atPC fetched (.nil _ tail.first_running))

#print axioms path_platform

end Crypto.BlsAggregateKeys.ARM64
