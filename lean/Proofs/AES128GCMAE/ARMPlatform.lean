import Proofs.AES128GCMAE.ARMLinked
import Proofs.AES128CTR.ARM64PlatformFrame

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved checkPlatformImage ctr_platform_image fetched_platform_frame)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
private theorem image_platform (base : BitVec 64) (routine : Image) : checkPlatformImage (imageAt base routine) = true := by
  cases routine with
  | wrapper => change checkPlatformImage (imageAt 0#64 .wrapper) = true; decide +kernel
  | aes child => exact ctr_platform_image child (aesBase base)
  | hash => change checkPlatformImage (imageAt 0#64 .hash) = true; decide +kernel

theorem platform_frame {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events out) : RegisterFrame platformReserved s out := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step before _ _ routine _ _ _ site _ _ rest =>
    exact (fetched_platform_frame (image_platform base routine) site).trans rest

end Crypto.AES128GCMAE.ARM64
