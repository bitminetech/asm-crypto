import Proofs.BlsKeyValidate.ARMImage
import Proofs.BlsKeyValidatePoint.ARMPlatform
import Proofs.BlsG1Uncompress.ARMPlatformPath
import Proofs.BlsG1InSubgroup.ARMPlatform

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

namespace Crypto.BlsKeyValidate.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG1Uncompress.ARM64 (keepsPlatform frame_checked fetched_checked)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.BlsKeyValidate.Image (arm64Instructions)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

private theorem wrapper_platform :
    (routineImage arm64Instructions 0#64).code.length = 4 * 23 ∧
    ∀ i : Fin 23, ((decodeAt (routineImage arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) : RegisterFrame protectedRegister s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step s _ op image _ allowed live atPC fetched tail ih =>
    apply RegisterFrame.trans _ ih
    rcases image with _ | part
    · exact frame_checked s op (fetched_checked arm64Instructions base s.pc op 23
        wrapper_platform.1 wrapper_platform.2 atPC)
    · have site : (BlsKeyValidatePoint.ARM64.imageAt (pointBase base) part).fetch s.pc = some op := atPC
      have bytes : (BlsKeyValidatePoint.ARM64.imageAt (pointBase base) part).fetchMem s.mem s.pc =
          some op := fetched
      exact BlsKeyValidatePoint.ARM64.path_platform
        (.step (routine := part) allowed live site bytes (.nil _ tail.first_running))

#print axioms path_platform

end Crypto.BlsKeyValidate.ARM64
